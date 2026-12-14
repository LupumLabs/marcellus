import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol
import Navier.RegisteredSchur.PhysicalSchur

/-! Residual certificates for the orthogonal projection onto the registered
gradient span. Every load and Gram row is computed in the common physical metric. -/

namespace Navier.RegisteredSchur.ProjectionResidual

set_option autoImplicit false
set_option warningAsError true

open Matrix RectangularField RegisteredTrace TraceSchur PhysicalSchur SchurRealization
open scoped BigOperators RealInnerProductSpace

noncomputable section

abbrev ScalarIndex (p : ℕ) := BubbleIndex p ⊕ RowIndex
abbrev Coefficients (p : ℕ) := ScalarIndex p → ℝ

/-- The actual bubble and edge gradients in their registered order. -/
def registeredGradient (p : ℕ) : ScalarIndex p → PatchField :=
  Sum.elim (bubbleField p) (edgeField p)

def registeredGradientSpan (p : ℕ) : Submodule ℝ PatchField :=
  Submodule.span ℝ (Set.range (registeredGradient p))

instance registeredGradientSpan_finiteDimensional (p : ℕ) :
    FiniteDimensional ℝ (registeredGradientSpan p) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range (registeredGradient p))

/-- Synthesize a feasible trial gradient from its complete coefficient vector. -/
def synthesis (p : ℕ) : Coefficients p →ₗ[ℝ] PatchField :=
  Fintype.linearCombination ℝ (registeredGradient p)

theorem range_synthesis (p : ℕ) : (synthesis p).range = registeredGradientSpan p :=
  Fintype.range_linearCombination ℝ (registeredGradient p)

theorem synthesis_mem (p : ℕ) (c : Coefficients p) :
    synthesis p c ∈ registeredGradientSpan p := by
  rw [← range_synthesis]
  exact ⟨c, rfl⟩

/-- The load records the physical pairing with every registered gradient column. -/
def load (p : ℕ) : PatchField →ₗ[ℝ] Coefficients p :=
  LinearMap.pi fun i => (innerSL ℝ (registeredGradient p i)).toLinearMap

@[simp]
theorem load_apply (p : ℕ) (V : PatchField) (i : ScalarIndex p) :
    load p V i = ⟪registeredGradient p i, V⟫ := rfl

def registeredGram (p : ℕ) : Matrix (ScalarIndex p) (ScalarIndex p) ℝ :=
  Matrix.gram ℝ (registeredGradient p)

abbrev bubbleGram (p : ℕ) : Matrix (BubbleIndex p) (BubbleIndex p) ℝ :=
  Matrix.gram ℝ (bubbleField p)

abbrev coupling (p : ℕ) : Matrix (BubbleIndex p) RowIndex ℝ :=
  (bubbleGram p)⁻¹ * crossGram (bubbleField p) (edgeField p)

theorem coupling_checked (p : ℕ) :
    bubbleGram p * coupling p = crossGram (bubbleField p) (edgeField p) :=
  BubbleIndependence.bubble_gram_solve p _

theorem bubbleSolve_eq_inverse (p : ℕ) {U r : BubbleIndex p → ℝ}
    (solve : bubbleGram p *ᵥ U = r) : U = (bubbleGram p)⁻¹ *ᵥ r := by
  have hdet : IsUnit (bubbleGram p).det :=
    isUnit_iff_ne_zero.mpr (BubbleIndependence.bubble_gram_det_ne_zero p)
  rw [← solve, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

theorem registeredGram_blocks (p : ℕ) :
    registeredGram p = ScalarSchur.gram (bubbleGram p) (crossGram (bubbleField p) (edgeField p))
      (Matrix.gram ℝ (edgeField p)) :=
  (jointGram_eq_gram (bubbleField p) (edgeField p)).symm

theorem inner_synthesis_left (p : ℕ) (c : Coefficients p) (V : PatchField) :
    ⟪synthesis p c, V⟫ = c ⬝ᵥ load p V := by
  simp only [synthesis, Fintype.linearCombination_apply, sum_inner, real_inner_smul_left,
    dotProduct, load_apply]

theorem load_synthesis (p : ℕ) (c : Coefficients p) :
    load p (synthesis p c) = registeredGram p *ᵥ c := by
  funext i
  simp only [load_apply, synthesis, Fintype.linearCombination_apply, inner_sum,
    real_inner_smul_right, registeredGram, Matrix.mulVec, dotProduct, gram_apply, mul_comm]

/-- The checked normal equations identify the physical orthogonal projection. -/
theorem projection_eq_synthesis_of_solve (p : ℕ) (V : PatchField) (c : Coefficients p)
    (solve : registeredGram p *ᵥ c = load p V) :
    (registeredGradientSpan p).starProjection V = synthesis p c := by
  refine (registeredGradientSpan p).eq_starProjection_of_mem_of_inner_eq_zero
    (synthesis_mem p c) ?_
  intro w hw
  rw [← range_synthesis] at hw
  obtain ⟨d, rfl⟩ := hw
  rw [real_inner_comm, inner_synthesis_left, map_sub, load_synthesis, solve, sub_self,
    dotProduct_zero]

/-- The joint coefficient residual is linear in the physical input and trial. -/
def residualMap (p : ℕ) : PatchField × Coefficients p →ₗ[ℝ] Coefficients p :=
  (load p).comp (LinearMap.fst ..) -
    (registeredGram p).mulVecLin.comp (LinearMap.snd ..)

def bubbleResidualMap (p : ℕ) : PatchField × Coefficients p →ₗ[ℝ] (BubbleIndex p → ℝ) :=
  (LinearMap.pi fun i : BubbleIndex p => LinearMap.proj (Sum.inl i)).comp (residualMap p)

def edgeResidualMap (p : ℕ) : PatchField × Coefficients p →ₗ[ℝ] (RowIndex → ℝ) :=
  (LinearMap.pi fun i : RowIndex => LinearMap.proj (Sum.inr i)).comp (residualMap p)

/-- The edge residual subtracts the contribution of the same coupling solve
that defines the registered Schur complement. -/
def signedEdgeResidualMap (p : ℕ) : PatchField × Coefficients p →ₗ[ℝ] (RowIndex → ℝ) :=
  edgeResidualMap p - (coupling p)ᵀ.mulVecLin.comp (bubbleResidualMap p)

abbrev residual (p : ℕ) (V : PatchField) (L : Coefficients p) := residualMap p (V, L)
abbrev bubbleResidual (p : ℕ) (V : PatchField) (L : Coefficients p) := bubbleResidualMap p (V, L)
abbrev edgeResidual (p : ℕ) (V : PatchField) (L : Coefficients p) := edgeResidualMap p (V, L)
abbrev signedEdgeResidual (p : ℕ) (V : PatchField) (L : Coefficients p) :=
  signedEdgeResidualMap p (V, L)

theorem residual_eq (p : ℕ) (V : PatchField) (L : Coefficients p) :
    residual p V L = load p V - registeredGram p *ᵥ L := rfl

theorem residual_apply (p : ℕ) (V : PatchField) (L : Coefficients p) (i : ScalarIndex p) :
    residual p V L i = ⟪registeredGradient p i, V⟫ - (registeredGram p *ᵥ L) i := rfl

@[simp]
theorem bubbleResidual_apply (p : ℕ) (V : PatchField) (L : Coefficients p) (i : BubbleIndex p) :
    bubbleResidual p V L i = residual p V L (.inl i) := rfl

@[simp]
theorem edgeResidual_apply (p : ℕ) (V : PatchField) (L : Coefficients p) (i : RowIndex) :
    edgeResidual p V L i = residual p V L (.inr i) := rfl

theorem residual_eq_load_sub (p : ℕ) (V : PatchField) (L : Coefficients p) :
    residual p V L = load p (V - synthesis p L) := by
  rw [residual_eq, map_sub, load_synthesis]

theorem signedEdgeResidual_eq (p : ℕ) (V : PatchField) (L : Coefficients p) :
    signedEdgeResidual p V L = edgeResidual p V L - (coupling p)ᵀ *ᵥ bubbleResidual p V L :=
  rfl

theorem residual_eq_sum_elim (p : ℕ) (V : PatchField) (L : Coefficients p) :
    residual p V L = Sum.elim (bubbleResidual p V L) (edgeResidual p V L) := by
  funext i
  cases i <;> rfl

private theorem fromRows_replicateCol {b e : Type*} (x : b → ℝ) (y : e → ℝ) :
    fromRows (replicateCol Unit x) (replicateCol Unit y) = replicateCol Unit (Sum.elim x y) := by
  ext (i | i) j <;> rfl

private theorem replicateCol_sub {i : Type*} (x y : i → ℝ) :
    replicateCol Unit (x - y) = replicateCol Unit x - replicateCol Unit y := rfl

private theorem twoStageSolve_vec {b e : Type*} [Fintype b] [Fintype e]
    {A : Matrix b b ℝ} {E X : Matrix b e ℝ} {D : Matrix e e ℝ}
    {rB U : b → ℝ} {rE Z : e → ℝ} (hA : Aᵀ = A) (hX : A * X = E)
    (hU : A *ᵥ U = rB) (hZ : ScalarSchur.schur D E X *ᵥ Z = rE - Xᵀ *ᵥ rB) :
    let W := Sum.elim (U - X *ᵥ Z) Z
    ScalarSchur.gram A E D *ᵥ W = Sum.elim rB rE ∧
      Sum.elim rB rE ⬝ᵥ W = rB ⬝ᵥ U + (rE - Xᵀ *ᵥ rB) ⬝ᵥ Z := by
  have hUc : A * replicateCol Unit U = replicateCol Unit rB := by
    rw [← replicateCol_mulVec, hU]
  have hZc : ScalarSchur.schur D E X * replicateCol Unit Z =
      ScalarSchur.residualize X (replicateCol Unit rB) (replicateCol Unit rE) := by
    rw [ScalarSchur.residualize, ← replicateCol_mulVec, ← replicateCol_mulVec,
      ← replicateCol_sub, hZ]
  obtain ⟨hW, henergy⟩ := ScalarSchur.twoStageSolve hA hX hUc hZc
  dsimp only at hW henergy ⊢
  rw [← replicateCol_mulVec, ← replicateCol_sub, fromRows_replicateCol, ← replicateCol_mulVec,
    fromRows_replicateCol, replicateCol_inj] at hW
  rw [← replicateCol_mulVec, ← replicateCol_sub, fromRows_replicateCol, fromRows_replicateCol,
    ScalarSchur.residualize, ← replicateCol_mulVec Xᵀ rB, ← replicateCol_sub] at henergy
  refine ⟨hW, ?_⟩
  simpa only [transpose_replicateCol, Matrix.add_apply, replicateRow_mul_replicateCol_apply] using
    congrArg (fun M : Matrix Unit Unit ℝ => M () ()) henergy

/-- The exact physical error energy is the sum of the checked bubble and edge
response energies for the common registered residual. -/
theorem projectionResidual_sq_eq {p : ℕ} (V : PatchField) (L : Coefficients p)
    (U : BubbleIndex p → ℝ) (Z : RowIndex → ℝ)
    (hU : bubbleGram p *ᵥ U = bubbleResidual p V L)
    (hZ : registeredSchur p *ᵥ Z = signedEdgeResidual p V L) :
    ‖(registeredGradientSpan p).starProjection V - synthesis p L‖ ^ 2 =
      bubbleResidual p V L ⬝ᵥ U + signedEdgeResidual p V L ⬝ᵥ Z := by
  have hA : (bubbleGram p)ᵀ = bubbleGram p := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_gram ℝ (bubbleField p)
  have hZ' : ScalarSchur.schur (Matrix.gram ℝ (edgeField p))
      (crossGram (bubbleField p) (edgeField p)) (coupling p) *ᵥ Z =
      edgeResidual p V L - (coupling p)ᵀ *ᵥ bubbleResidual p V L := hZ
  obtain ⟨hW, henergy⟩ := twoStageSolve_vec hA (coupling_checked p) hU hZ'
  let W : Coefficients p := Sum.elim (U - coupling p *ᵥ Z) Z
  have hsolve : registeredGram p *ᵥ W = residual p V L := by
    rw [registeredGram_blocks, residual_eq_sum_elim]
    exact hW
  have hproj := projection_eq_synthesis_of_solve p (V - synthesis p L) W
    (hsolve.trans (residual_eq_load_sub p V L))
  rw [map_sub, (registeredGradientSpan p).starProjection_eq_self_iff.mpr (synthesis_mem p L)]
    at hproj
  rw [hproj, ← real_inner_self_eq_norm_sq, inner_synthesis_left, load_synthesis, hsolve,
    dotProduct_comm W, residual_eq_sum_elim]
  exact henergy

private theorem registeredSchur_surjective {p : ℕ} (hp : 4 ≤ p) :
    Function.Surjective (registeredSchur p).mulVec := by
  change Function.Surjective (registeredSchur p).mulVecLin
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  simp only [Matrix.mulVecLin_apply] at hz
  have h := registeredSchur_floor hp z
  rw [hz, dotProduct_zero] at h
  have hz₀ : 0 ≤ z ⬝ᵥ z := by simpa only [star_trivial] using dotProduct_star_self_nonneg z
  exact dotProduct_self_eq_zero.mp (le_antisymm (by linarith only [h]) hz₀)

private theorem edge_energy_le {p : ℕ} (hp : 4 ≤ p) (s Z : RowIndex → ℝ)
    (solve : registeredSchur p *ᵥ Z = s) : s ⬝ᵥ Z ≤ 50688 * (s ⬝ᵥ s) := by
  have hfloor := registeredSchur_floor hp Z
  rw [solve, dotProduct_comm Z s] at hfloor
  have hs : 0 ≤ s ⬝ᵥ s := by simpa only [star_trivial] using dotProduct_star_self_nonneg s
  have hZ : 0 ≤ Z ⬝ᵥ Z := by simpa only [star_trivial] using dotProduct_star_self_nonneg Z
  have hscale : Z ⬝ᵥ Z ≤ 50688 * (s ⬝ᵥ Z) := by linarith only [hfloor]
  have hcs : (s ⬝ᵥ Z) ^ 2 ≤ (s ⬝ᵥ s) * (Z ⬝ᵥ Z) := by
    simpa only [dotProduct, pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s Z
  have hsq : (s ⬝ᵥ Z) ^ 2 ≤ (50688 * (s ⬝ᵥ s)) * (s ⬝ᵥ Z) := by
    calc
      _ ≤ (s ⬝ᵥ s) * (Z ⬝ᵥ Z) := hcs
      _ ≤ (s ⬝ᵥ s) * (50688 * (s ⬝ᵥ Z)) := mul_le_mul_of_nonneg_left hscale hs
      _ = _ := by ring
  by_cases hzero : s ⬝ᵥ Z = 0
  · rw [hzero]
    exact mul_nonneg (by norm_num) hs
  · have hpos : 0 < s ⬝ᵥ Z :=
      lt_of_le_of_ne ((mul_nonneg (by norm_num) hZ).trans hfloor) (Ne.symm hzero)
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using hsq) hpos

/-- Pay the physical projection error with a checked bubble solve and the
signed edge residual measured against the registered Schur floor. -/
theorem projectionResidual_sq_le {p : ℕ} (hp : 4 ≤ p) (V : PatchField) (L : Coefficients p)
    (U : BubbleIndex p → ℝ) (hU : bubbleGram p *ᵥ U = bubbleResidual p V L) :
    ‖(registeredGradientSpan p).starProjection V - synthesis p L‖ ^ 2 ≤
      bubbleResidual p V L ⬝ᵥ U + 50688 * (signedEdgeResidual p V L ⬝ᵥ signedEdgeResidual p V L) := by
  obtain ⟨Z, hZ⟩ := registeredSchur_surjective hp (signedEdgeResidual p V L)
  rw [projectionResidual_sq_eq V L U Z hU hZ]
  exact add_le_add_right (edge_energy_le hp _ _ hZ) _

end
end Navier.RegisteredSchur.ProjectionResidual

/-- info: 'Navier.RegisteredSchur.ProjectionResidual.projectionResidual_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.ProjectionResidual.projectionResidual_sq_eq

/-- info: 'Navier.RegisteredSchur.ProjectionResidual.projectionResidual_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.ProjectionResidual.projectionResidual_sq_le
