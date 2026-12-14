import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram
import Navier.RegisteredSchur.RegisteredAction

/-! A registered trial correction and one common scalar trial give a joint
Schur certificate in the named, unnormalized physical mass coordinates. -/

namespace Navier.TrialSchurCertificate.TrialCertificate

open Matrix
open Navier.HangingFaceFlux.RepairContract.FiniteComparison
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling
open Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell
open Navier.RegisteredSchur
open RectangularField (PatchField)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem two_inner_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {c : ℝ} (hc : 0 < c) :
    -(c * ‖x‖ ^ 2 + ‖y‖ ^ 2 / c) ≤ 2 * inner ℝ x y := by
  have h := sq_nonneg ‖c • x + y‖
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    real_inner_smul_left, mul_pow] at h
  apply le_of_mul_le_mul_right _ hc
  have cancel : (‖y‖ ^ 2 / c) * c = ‖y‖ ^ 2 := div_mul_cancel₀ _ hc.ne'
  nlinarith only [h, cancel]

/-- Pay the mixed residual and the scalar residual from the very same feasible
gradient. The projection identity bounds the gradient pairing in shifted energy
and its positive error square is credited before debiting the residual. -/
theorem shiftedForm_ge_trial_lower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U G : Submodule ℝ H) [U.HasOrthogonalProjection] [G.HasOrthogonalProjection]
    (floor : ∀ u : U, (11 / 40 : ℝ) * ‖(u : H)‖ ^ 2 ≤ ‖G.starProjection (u : H)‖ ^ 2)
    (v : H) (g : G) (u : U) {η : ℝ} (hη : 0 < η) :
    dualLower v (g : H) - (27 / 100 : ℝ) * ‖v‖ ^ 2 -
      200 * (1 + η) * ‖computedMixedProjection U (27 / 100) v (g : H)‖ ^ 2 -
      (54 + 55 / η) * ‖G.starProjection v - (g : H)‖ ^ 2 ≤
      shiftedProjectionForm G (27 / 100) ((u : H) + v) := by
  let k := shiftedProjectionForm G (27 / 100) (u : H)
  let b := computedMixedProjection U (27 / 100) v (g : H)
  let z := G.orthogonalProjectionOnto v - g
  let j := projectionRestriction G U u
  have hu : ‖u‖ ^ 2 ≤ 200 * k := by
    change ‖(u : H)‖ ^ 2 ≤ _
    unfold k shiftedProjectionForm
    linarith only [floor u]
  have hj : ‖j‖ ^ 2 ≤ 55 * k := by
    change ‖G.starProjection (u : H)‖ ^ 2 ≤ _
    change ‖(u : H)‖ ^ 2 ≤ _ at hu
    unfold k shiftedProjectionForm at hu ⊢
    linarith only [hu]
  have hsum : 0 < 1 + η := by linarith only [hη]
  let c₁ : ℝ := 1 / (200 * (1 + η))
  let c₂ : ℝ := η / (55 * (1 + η))
  have hc₁ : 0 < c₁ := div_pos (by norm_num) (mul_pos (by norm_num) hsum)
  have hc₂ : 0 < c₂ := div_pos hη (mul_pos (by norm_num) hsum)
  have hsplit : c₁ * ‖u‖ ^ 2 + c₂ * ‖j‖ ^ 2 ≤ k := by
    calc
      _ ≤ c₁ * (200 * k) + c₂ * (55 * k) :=
        add_le_add (mul_le_mul_of_nonneg_left hu hc₁.le) (mul_le_mul_of_nonneg_left hj hc₂.le)
      _ = k := by dsimp only [c₁, c₂]; field_simp
  have hprice₁ : ‖b‖ ^ 2 / c₁ = 200 * (1 + η) * ‖b‖ ^ 2 := by
    dsimp only [c₁]
    field_simp
  have hprice₂ : ‖z‖ ^ 2 / c₂ = (55 + 55 / η) * ‖z‖ ^ 2 := by
    dsimp only [c₂]
    field_simp
    ring
  have h₁ := two_inner_lower u b hc₁
  have h₂ := two_inner_lower j z hc₂
  rw [hprice₁, real_inner_comm b u] at h₁
  rw [hprice₂, real_inner_comm z j] at h₂
  have hm : shiftedProjectionCross G (27 / 100) (u : H) v =
      inner ℝ b u + inner ℝ z j := by
    rw [← shiftedProjectionLoad_pair U G, shiftedProjectionLoad_eq_feasible_add_residual U G _ v g,
      inner_add_left, projectionRestriction_adjoint]
  rw [shiftedProjectionForm_add G _ (u : H) v, hm,
    shiftedProjectionForm_eq_feasible_add_residual_sq G _ (v := v) g.property]
  change dualLower v (g : H) - (27 / 100 : ℝ) * ‖v‖ ^ 2 -
    200 * (1 + η) * ‖b‖ ^ 2 - (54 + 55 / η) * ‖z‖ ^ 2 ≤
    k + 2 * (inner ℝ b u + inner ℝ z j) +
      (dualLower v (g : H) - (27 / 100 : ℝ) * ‖v‖ ^ 2 + ‖z‖ ^ 2)
  linarith only [h₁, h₂, hsplit]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The raw pairing matrix between two finite physical field maps. -/
def pairingMatrix (A : (ι → ℝ) →ₗ[ℝ] PatchField) (B : (κ → ℝ) →ₗ[ℝ] PatchField) :
    Matrix ι κ ℝ :=
  LinearMap.toMatrix' ((LinearMap.pi fun i : ι =>
    (innerSL ℝ (A (Pi.single i 1))).toLinearMap).comp B)

theorem pairingMatrix_form (A : (ι → ℝ) →ₗ[ℝ] PatchField) (B : (κ → ℝ) →ₗ[ℝ] PatchField)
    (x : ι → ℝ) (y : κ → ℝ) : x ⬝ᵥ (pairingMatrix A B *ᵥ y) = inner ℝ (A x) (B y) := by
  rw [pairingMatrix, LinearMap.toMatrix'_mulVec]
  change (∑ i, x i * inner ℝ (A (Pi.single i 1)) (B y)) = _
  simp only [← real_inner_smul_left, ← sum_inner, ← map_smul, ← map_sum]
  rw [show (∑ i, x i • Pi.single i (1 : ℝ)) = x by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single x]

open RegisteredVelocity (eliminated rawRetained)
open RegisteredAction (massLift)
open ProjectionResidual (ScalarIndex Coefficients)
open RegisteredTrace (BubbleIndex)
open TraceSchur (RowIndex)

/-- Trial data in the fixed fifteen named trace coordinates. The eliminated
basis encodes full physical coverage and injectivity, independent of the support
chosen for the trial correction. -/
structure Trial (p : ℕ) (ι : Type*) where
  basis : (ι → ℝ) ≃ₗ[ℝ] eliminated p
  correction : Matrix ι (Fin 15) ℝ
  scalarTrial : Matrix (ScalarIndex p) (Fin 15) ℝ

namespace Trial

variable {p : ℕ} (t : Trial p ι)

def basisField : (ι → ℝ) →ₗ[ℝ] PatchField :=
  (eliminated p).subtype.comp t.basis.toLinearMap

def response : (Fin 15 → ℝ) →ₗ[ℝ] eliminated p :=
  t.basis.toLinearMap.comp t.correction.toLin'

def corrected : (Fin 15 → ℝ) →ₗ[ℝ] PatchField :=
  correctedComplement (eliminated p) (massLift p) t.response

def gradient : (Fin 15 → ℝ) →ₗ[ℝ] PatchField :=
  (ProjectionResidual.synthesis p).comp t.scalarTrial.toLin'

def mass : Matrix ι ι ℝ := pairingMatrix t.basisField t.basisField

def retainedMass (p : ℕ) : Matrix (Fin 15) (Fin 15) ℝ := pairingMatrix (massLift p) (massLift p)

def load : Matrix (ScalarIndex p) (Fin 15) ℝ :=
  LinearMap.toMatrix' ((ProjectionResidual.load p).comp t.corrected)

def basisLoad : Matrix (ScalarIndex p) ι ℝ :=
  LinearMap.toMatrix' ((ProjectionResidual.load p).comp t.basisField)

/-- The complete signed covector of the corrected field using its scalar trial. -/
def mixedResidual : Matrix ι (Fin 15) ℝ :=
  t.basisLoadᵀ * t.scalarTrial - (27 / 100 : ℝ) • pairingMatrix t.basisField t.corrected

/-- The feasible dual score, including the shifted physical mass of the corrected field. -/
def feasibleScore : Matrix (Fin 15) (Fin 15) ℝ :=
  t.loadᵀ * t.scalarTrial + t.scalarTrialᵀ * t.load -
    t.scalarTrialᵀ * (ProjectionResidual.registeredGram p * t.scalarTrial) -
    (27 / 100 : ℝ) • pairingMatrix t.corrected t.corrected

def bubbleResidual : Matrix (BubbleIndex p) (Fin 15) ℝ :=
  LinearMap.toMatrix' ((ProjectionResidual.bubbleResidualMap p).comp
    (t.corrected.prod t.scalarTrial.toLin'))

def edgeResidual : Matrix RowIndex (Fin 15) ℝ :=
  LinearMap.toMatrix' ((ProjectionResidual.edgeResidualMap p).comp
    (t.corrected.prod t.scalarTrial.toLin'))

omit [Fintype ι] [DecidableEq ι] in
private theorem gradient_apply (x : Fin 15 → ℝ) :
    t.gradient x = ProjectionResidual.synthesis p (t.scalarTrial *ᵥ x) := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem load_apply (x : Fin 15 → ℝ) :
    t.load *ᵥ x = ProjectionResidual.load p (t.corrected x) := by
  rw [load, LinearMap.toMatrix'_mulVec]
  rfl

private theorem basisLoad_apply (x : ι → ℝ) :
    t.basisLoad *ᵥ x = ProjectionResidual.load p (t.basisField x) := by
  rw [basisLoad, LinearMap.toMatrix'_mulVec]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem bubbleResidual_apply (x : Fin 15 → ℝ) :
    t.bubbleResidual *ᵥ x = ProjectionResidual.bubbleResidual p (t.corrected x)
      (t.scalarTrial *ᵥ x) := by
  rw [bubbleResidual, LinearMap.toMatrix'_mulVec]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem edgeResidual_apply (x : Fin 15 → ℝ) :
    t.edgeResidual *ᵥ x = ProjectionResidual.edgeResidual p (t.corrected x)
      (t.scalarTrial *ᵥ x) := by
  rw [edgeResidual, LinearMap.toMatrix'_mulVec]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem feasibleScore_form (x : Fin 15 → ℝ) :
    x ⬝ᵥ (t.feasibleScore *ᵥ x) =
      dualLower (t.corrected x) (t.gradient x) - (27 / 100 : ℝ) * ‖t.corrected x‖ ^ 2 := by
  have pair : (t.scalarTrial *ᵥ x) ⬝ᵥ ProjectionResidual.load p (t.corrected x) =
      inner ℝ (t.corrected x) (t.gradient x) := by
    rw [real_inner_comm (t.gradient x), t.gradient_apply, ProjectionResidual.inner_synthesis_left]
  have gradMass : (t.scalarTrial *ᵥ x) ⬝ᵥ
      (ProjectionResidual.registeredGram p *ᵥ (t.scalarTrial *ᵥ x)) = ‖t.gradient x‖ ^ 2 := by
    rw [← ProjectionResidual.load_synthesis, ← ProjectionResidual.inner_synthesis_left,
      real_inner_self_eq_norm_sq, t.gradient_apply]
  simp only [feasibleScore, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul,
    t.load_apply, pairingMatrix_form,
    real_inner_self_eq_norm_sq, dualLower]
  rw [← Matrix.mulVec_mulVec x, gradMass, dotProduct_comm (ProjectionResidual.load p _), pair]
  ring

theorem mixedResidual_form (y : ι → ℝ) (x : Fin 15 → ℝ) :
    y ⬝ᵥ (t.mixedResidual *ᵥ x) =
      inner ℝ (t.basis y) (computedMixedProjection (eliminated p) (27 / 100)
        (t.corrected x) (t.gradient x)) := by
  rw [computedMixedProjection, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    inner_sub_right, real_inner_smul_right]
  simp only [mixedResidual, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_transpose_mul, t.basisLoad_apply, pairingMatrix_form]
  rw [dotProduct_comm, ← ProjectionResidual.inner_synthesis_left, ← t.gradient_apply, real_inner_comm]
  rfl

/-- The exact eliminated mass solve gives the mixed residual Gram for this trial. -/
theorem mixedGram_form_of_mass_solve (solution : Matrix ι (Fin 15) ℝ)
    (solves : t.mass * solution = t.mixedResidual) (x : Fin 15 → ℝ) :
    x ⬝ᵥ ((t.mixedResidualᵀ * solution) *ᵥ x) =
      ‖computedMixedProjection (eliminated p) (27 / 100) (t.corrected x) (t.gradient x)‖ ^ 2 := by
  let b := computedMixedProjection (eliminated p) (27 / 100) (t.corrected x) (t.gradient x)
  let w := solution *ᵥ x
  have hw : t.mass *ᵥ w = t.mixedResidual *ᵥ x := by
    rw [show w = solution *ᵥ x by rfl, Matrix.mulVec_mulVec, solves]
  have hb : t.basis w = b := by
    apply ext_inner_left (𝕜 := ℝ)
    intro v
    obtain ⟨y, rfl⟩ := t.basis.surjective v
    change inner ℝ (t.basisField y) (t.basisField w) = inner ℝ (t.basis y) b
    rw [← pairingMatrix_form, ← Trial.mass, hw, t.mixedResidual_form]
  rw [dotProduct_transpose_mul, dotProduct_comm]
  change w ⬝ᵥ (t.mixedResidual *ᵥ x) = ‖b‖ ^ 2
  rw [t.mixedResidual_form, hb, real_inner_self_eq_norm_sq]

end Trial

/-- Every checked identity uses the same registered scalar trial. The bubble
solve and the edge coupling are checked separately before the joint scalar error
Gram is accepted. -/
structure ResidualCheck {p : ℕ} (t : Trial p ι) where
  massSolution : Matrix ι (Fin 15) ℝ
  bubbleSolution : Matrix (BubbleIndex p) (Fin 15) ℝ
  edgeCoupling : Matrix (BubbleIndex p) RowIndex ℝ
  scalarBudget : Matrix (Fin 15) (Fin 15) ℝ
  massEquation : t.mass * massSolution = t.mixedResidual
  bubbleEquation : ProjectionResidual.bubbleGram p * bubbleSolution = t.bubbleResidual
  couplingEquation : ProjectionResidual.bubbleGram p * edgeCoupling =
    SchurRealization.crossGram (PhysicalSchur.bubbleField p) (PhysicalSchur.edgeField p)
  budget : (scalarBudget - JointResidualBudget.energyGram t.bubbleResidual bubbleSolution
    (t.edgeResidual - edgeCouplingᵀ * t.bubbleResidual)).PosSemidef

namespace ResidualCheck

variable {p : ℕ} {t : Trial p ι} (c : ResidualCheck t)

def mixedGram : Matrix (Fin 15) (Fin 15) ℝ := t.mixedResidualᵀ * c.massSolution

def slack (η : ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  t.feasibleScore + (1 / 100 : ℝ) • Trial.retainedMass p -
    (200 * (1 + η)) • c.mixedGram - (54 + 55 / η) • c.scalarBudget

private theorem coupling_eq : c.edgeCoupling = ProjectionResidual.coupling p := by
  let G := ProjectionResidual.bubbleGram p
  have hdet : IsUnit G.det :=
    isUnit_iff_ne_zero.mpr (BubbleIndependence.bubble_gram_det_ne_zero p)
  change c.edgeCoupling = G⁻¹ * _
  rw [← c.couplingEquation, ← Matrix.mul_assoc]
  change c.edgeCoupling = (G⁻¹ * G) * c.edgeCoupling
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

theorem mixedGram_form (x : Fin 15 → ℝ) : x ⬝ᵥ (c.mixedGram *ᵥ x) =
    ‖computedMixedProjection (eliminated p) (27 / 100) (t.corrected x) (t.gradient x)‖ ^ 2 :=
  t.mixedGram_form_of_mass_solve c.massSolution c.massEquation x

theorem scalarError_le (hp : 4 ≤ p) (x : Fin 15 → ℝ) :
    ‖(ProjectionResidual.registeredGradientSpan p).starProjection (t.corrected x) - t.gradient x‖ ^ 2 ≤
      x ⬝ᵥ (c.scalarBudget *ᵥ x) := by
  have solved : ProjectionResidual.bubbleGram p *ᵥ (c.bubbleSolution *ᵥ x) =
      ProjectionResidual.bubbleResidual p (t.corrected x) (t.scalarTrial *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, c.bubbleEquation, t.bubbleResidual_apply]
  have edge : (t.edgeResidual - c.edgeCouplingᵀ * t.bubbleResidual) *ᵥ x =
      ProjectionResidual.signedEdgeResidual p (t.corrected x) (t.scalarTrial *ᵥ x) := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, c.coupling_eq, t.bubbleResidual_apply,
      t.edgeResidual_apply, ProjectionResidual.signedEdgeResidual_eq]
  have hbudget := c.budget.dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, JointResidualBudget.energyGram_apply,
    t.bubbleResidual_apply, edge, sub_nonneg] at hbudget
  rw [t.gradient_apply]
  exact (ProjectionResidual.projectionResidual_sq_le hp _ _ _ solved).trans hbudget

/-- One joint slack check bounds the physical energy against every correction
in the full eliminated space. -/
theorem shiftedForm_lower (hp : 4 ≤ p)
    (floor : ∀ u : eliminated p, (11 / 40 : ℝ) * ‖(u : PatchField)‖ ^ 2 ≤
      ‖(ProjectionResidual.registeredGradientSpan p).starProjection (u : PatchField)‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (accepted : (c.slack η).PosSemidef)
    (x : Fin 15 → ℝ) (u : eliminated p) :
    -(1 / 100 : ℝ) * ‖massLift p x‖ ^ 2 ≤
      shiftedProjectionForm (ProjectionResidual.registeredGradientSpan p) (27 / 100)
        ((u : PatchField) + t.corrected x) := by
  let G := ProjectionResidual.registeredGradientSpan p
  let g : G := ⟨t.gradient x, by rw [t.gradient_apply]; exact ProjectionResidual.synthesis_mem p _⟩
  have hphysical := shiftedForm_ge_trial_lower (eliminated p) G floor (t.corrected x) g u hη
  have hscalar := mul_le_mul_of_nonneg_left (c.scalarError_le hp x)
    (by positivity : 0 ≤ 54 + 55 / η)
  have hslack := accepted.dotProduct_mulVec_nonneg x
  simp only [star_trivial, slack, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, t.feasibleScore_form,
    Trial.retainedMass, pairingMatrix_form, real_inner_self_eq_norm_sq, c.mixedGram_form] at hslack
  dsimp only [g, G] at hphysical
  linarith only [hphysical, hscalar, hslack]

private theorem namedLift_lower (hp : 4 ≤ p)
    (floor : ∀ u : eliminated p, (11 / 40 : ℝ) * ‖(u : PatchField)‖ ^ 2 ≤
      ‖(ProjectionResidual.registeredGradientSpan p).starProjection (u : PatchField)‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (accepted : (c.slack η).PosSemidef)
    (x : Fin 15 → ℝ) (u : eliminated p) :
    -(1 / 100 : ℝ) * ‖massLift p x‖ ^ 2 ≤
      shiftedProjectionForm (ProjectionResidual.registeredGradientSpan p) (27 / 100)
        ((u : PatchField) + massLift p x) := by
  have bound := c.shiftedForm_lower hp floor hη accepted x (u + t.response x)
  have same : ((u + t.response x : eliminated p) : PatchField) + t.corrected x =
      (u : PatchField) + massLift p x := by
    simp only [Trial.corrected, correctedComplement, LinearMap.sub_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, Submodule.coe_add]
    abel
  rwa [same] at bound

/-- The same slack pays the exact Schur infimum in the physical quotient mass. -/
theorem schur_lower (hp : 4 ≤ p)
    (floor : ∀ u : eliminated p, (11 / 40 : ℝ) * ‖(u : PatchField)‖ ^ 2 ≤
      ‖(ProjectionResidual.registeredGradientSpan p).starProjection (u : PatchField)‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (accepted : (c.slack η).PosSemidef) (x : Fin 15 → ℝ) :
    -(1 / 100 : ℝ) * ‖massLift p x‖ ^ 2 ≤ ⨅ u : eliminated p,
      shiftedProjectionForm (ProjectionResidual.registeredGradientSpan p) (27 / 100)
        ((u : PatchField) + massLift p x) :=
  le_ciInf (c.namedLift_lower hp floor hη accepted x)

/-- In a mass-isometric retained frame, every response, including the registered
degree-25 polynomial, satisfies the score target. -/
theorem responseScore_lower (hp : 4 ≤ p)
    (floor : ∀ u : eliminated p, (11 / 40 : ℝ) * ‖(u : PatchField)‖ ^ 2 ≤
      ‖(ProjectionResidual.registeredGradientSpan p).starProjection (u : PatchField)‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (accepted : (c.slack η).PosSemidef)
    (normalize : PhysicalResponse.Retained →ₗ[ℝ] (Fin 15 → ℝ))
    (mass : ∀ v, ‖RegisteredAction.retainedFrame p normalize v‖ = ‖v‖)
    (Y : PhysicalResponse.Retained →ₗ[ℝ] eliminated p) (v : PhysicalResponse.Retained) :
    let frame := RegisteredAction.retainedFrame p normalize;
    -(1 / 100 : ℝ) * ‖v‖ ^ 2 ≤ responseScore
      (PhysicalResponse.physicalOperator p (eliminated p))
      (PhysicalResponse.physicalLoad p (eliminated p) frame)
      (PhysicalResponse.physicalRetained p frame) Y v := by
  dsimp only
  rw [PhysicalResponse.physicalScore_eq]
  have bound := c.namedLift_lower hp floor hη accepted (normalize v) (-(Y v))
  have hnorm : ‖massLift p (normalize v)‖ = ‖v‖ := mass v
  have same : ((-(Y v) : eliminated p) : PatchField) + massLift p (normalize v) =
      RegisteredAction.retainedFrame p normalize v - (Y v : PatchField) := by
    change -(Y v : PatchField) + massLift p (normalize v) =
      massLift p (normalize v) - (Y v : PatchField)
    abel
  rwa [hnorm, same] at bound

/-- Lift the checked quotient deficit to the full terminal constrained space.
An admissible full gradient space inherits the same bound. -/
theorem registered_floor (hp : 4 ≤ p)
    (floor : ∀ u : eliminated p, (11 / 40 : ℝ) * ‖(u : PatchField)‖ ^ 2 ≤
      ‖(ProjectionResidual.registeredGradientSpan p).starProjection (u : PatchField)‖ ^ 2)
    (W : Submodule ℝ PatchField) [W.HasOrthogonalProjection]
    (admissible : ProjectionResidual.registeredGradientSpan p ≤ W)
    {η : ℝ} (hη : 0 < η) (accepted : (c.slack η).PosSemidef)
    {s : PatchField} (member : ∃ coeff : RegisteredVelocity.Coeff p,
      RegisteredVelocity.localRows p coeff = 0 ∧
      traceLoads ((1 / 2 : ℝ) ^ p) (RegisteredVelocity.quotientRows p coeff) = 0 ∧
      RegisteredVelocity.synthesis p coeff = s) :
    (13 / 50 : ℝ) * ‖s‖ ^ 2 ≤ ‖W.starProjection s‖ ^ 2 := by
  let U := eliminated p
  let G := ProjectionResidual.registeredGradientSpan p
  let R := rawRetained p
  have lift_eq (x : Fin 15 → ℝ) : massOrthogonalComplement U R x = massLift p x := by
    change R x - U.starProjection (R x) = Uᗮ.starProjection (R x)
    rw [Submodule.starProjection_orthogonal_val]
  obtain ⟨coeff, localRows_eq, traceRows_eq, synth_eq⟩ := member
  let x := freeTrace (RegisteredVelocity.quotientRows p coeff)
  have fiber : s - R x ∈ U := (RegisteredVelocity.named_fiber (by omega : 2 ≤ p) s x).mp
    ⟨coeff, localRows_eq, traceRows_eq, rfl, synth_eq⟩
  have hs : s ∈ U ⊔ R.range := Submodule.mem_sup.mpr
    ⟨s - R x, fiber, R x, ⟨x, rfl⟩, sub_add_cancel ..⟩
  have lower := floor_of_quotient_deficit G W admissible R t.response (θ := 27 / 100)
    (le_refl (U ⊔ R.range)) (by norm_num : (0 : ℝ) ≤ 1 / 100) (by
      intro u hu q
      change -(1 / 100 : ℝ) * ‖massOrthogonalComplement U R q‖ ^ 2 ≤
        shiftedProjectionForm G (27 / 100)
          (u + (massOrthogonalComplement U R q - (t.response q : PatchField)))
      rw [lift_eq]
      exact c.shiftedForm_lower hp floor hη accepted q ⟨u, hu⟩) hs
  convert lower using 1
  norm_num

end ResidualCheck

/-- Check a supplied rational diagonal factor by equality and signs. Zero
pivots are allowed for a semidefinite certificate. -/
def diagonalCheck {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℚ) (F : Matrix m n ℚ) (d : m → ℚ) : Bool :=
  decide (A = Fᵀ * Matrix.diagonal d * F ∧ ∀ i, 0 ≤ d i)

/-- Exact rational acceptance transfers to real quadratic forms. Use the
equality `bound` to attach the checked operand to its registered meaning. -/
theorem diagonalCheck_sound {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℚ} {F : Matrix m n ℚ} {d : m → ℚ} {target : Matrix n n ℝ}
    (bound : target = A.map (Rat.castHom ℝ)) (check : diagonalCheck A F d = true) :
    target.PosSemidef := by
  have h : A = Fᵀ * Matrix.diagonal d * F ∧ ∀ i, 0 ≤ d i := of_decide_eq_true check
  rw [bound, h.1, Matrix.map_mul (f := Rat.castHom ℝ), Matrix.map_mul (f := Rat.castHom ℝ),
    Matrix.transpose_map, Matrix.diagonal_map (map_zero (Rat.castHom ℝ))]
  apply posSemidef_of_diagonal_factor
  intro i
  change (0 : ℝ) ≤ (d i : ℝ)
  exact_mod_cast h.2 i

section Controls

private def windowK : Matrix (Fin 2) (Fin 2) ℚ := !![1/4, 1/8; 1/8, 1/4]
private def windowB : Fin 2 → ℚ := ![1/4, 0]

private def windowScore (z : Fin 2 → ℚ) : ℚ :=
  3 / 10 - 2 * (windowB ⬝ᵥ z) + z ⬝ᵥ (windowK *ᵥ z)

/-- The window is exactly stationary and has no initial outside load.
Its generated outside residual still reverses the verdict for the exact Schur score. -/
theorem outsideResidual_control :
    let trial : Fin 2 → ℚ := ![1, 0]
    let exactResponse : Fin 2 → ℚ := ![4/3, -2/3]
    let residual := windowB - windowK *ᵥ trial
    windowB 1 = 0 ∧ residual 0 = 0 ∧ residual 1 = -1/8 ∧
      windowScore trial = 1/20 ∧ windowK *ᵥ exactResponse = windowB ∧
      windowScore exactResponse = -1/30 ∧ windowScore exactResponse < -1/100 := by
  have solves : windowK *ᵥ ![4/3, -2/3] = windowB := by
    funext i
    fin_cases i <;> norm_num [windowB, windowK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, solves, ?_, ?_⟩ <;>
    norm_num [windowScore, windowB, windowK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def alignedLoads : Matrix (Fin 1) (Fin 2) ℚ := !![1/100, 1/100]

private def alignedSchur : Matrix (Fin 2) (Fin 2) ℚ :=
  (3/200 : ℚ) • 1 - (200 : ℚ) • (alignedLoadsᵀ * alignedLoads)

/-- Two coordinate tests pass the shifted Schur target, while the same loads
violate it on the sum of the two named directions. -/
theorem jointResidual_control :
    (∀ i, alignedSchur i i = -1/200) ∧
      let x : Fin 2 → ℚ := ![1, 1]
      (x ⬝ᵥ (alignedSchur *ᵥ x)) / (x ⬝ᵥ x) = -1/40 ∧
        (x ⬝ᵥ (alignedSchur *ᵥ x)) < (-1/100 : ℚ) * (x ⬝ᵥ x) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [alignedSchur, alignedLoads, Matrix.mul_apply, Matrix.one_apply]
  · norm_num [alignedSchur, alignedLoads, Matrix.mulVec, Matrix.mul_apply, Matrix.one_apply,
      dotProduct, Fin.sum_univ_two]

end Controls

end

end Navier.TrialSchurCertificate.TrialCertificate

/-- info: 'Navier.TrialSchurCertificate.TrialCertificate.shiftedForm_ge_trial_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TrialSchurCertificate.TrialCertificate.shiftedForm_ge_trial_lower

/-- info: 'Navier.TrialSchurCertificate.TrialCertificate.ResidualCheck.schur_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TrialSchurCertificate.TrialCertificate.ResidualCheck.schur_lower

/-- info: 'Navier.TrialSchurCertificate.TrialCertificate.ResidualCheck.registered_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TrialSchurCertificate.TrialCertificate.ResidualCheck.registered_floor

/-- info: 'Navier.TrialSchurCertificate.TrialCertificate.ResidualCheck.responseScore_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TrialSchurCertificate.TrialCertificate.ResidualCheck.responseScore_lower

/-- info: 'Navier.TrialSchurCertificate.TrialCertificate.diagonalCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.TrialSchurCertificate.TrialCertificate.diagonalCheck_sound
