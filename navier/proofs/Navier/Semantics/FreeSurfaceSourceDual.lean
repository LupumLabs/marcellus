import Navier.Semantics.FreeSurfaceHilbert
import Navier.Semantics.FreeSurfaceSourceCell
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The actual represented source residual in the complete primary form dual. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceSource
open Navier.FreeSurface

namespace Navier.Semantics.FreeSurfaceSourceDual

open MeasureTheory Set FreeSurfaceVertical FreeSurfacePolynomial FreeSurfacePrimitive
  FreeSurfacePhysical FreeSurfaceCellCertificate FreeSurfaceTimeCertificate
  FreeSurfaceSourceCell FreeSurfaceHilbert

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def actualPhysicalPoint (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) : Point :=
  ⟨physicalParameters r.parameters, parameters_inBox parameters⟩

/-- The general modal target keeps exactly the source's admitted physical tuple. -/
abbrev actualPositivePoint (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) : FreeSurfacePhysical.PositivePoint :=
  toPositivePoint (actualPhysicalPoint r parameters)

theorem actualPositivePoint_parameters (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) :
    (actualPositivePoint r parameters).1 = physicalParameters r.parameters := rfl

private def curvature (p : Point) (i : Fin 2) : V p →L[ℝ] L2 :=
  (PiLp.proj 2 (fun _ : Fin 2 => L2) i).comp (projectCurvature p)

private def topAtom (p : Point) (i : Fin 2) : StrongDual ℝ (V p) :=
  trace.comp (K.comp (curvature p i))

private def formAtom (p : Point) (words : Words) (i : Fin 2) : StrongDual ℝ (V p) :=
  (4 * p.1.viscosity / p.1.depth) •
      (innerSL ℝ (profile words).slopeL2).comp (K.comp (curvature p i)) +
    (p.1.viscosity / p.1.depth ^ 3) •
      (innerSL ℝ (depthCurvature p.1.depth (profile words))).comp
        (curvature p i + p.1.depth ^ 2 • K.comp (K.comp (curvature p i)))

private def massAtom (p : Point) (words : Words) (i : Fin 2) : StrongDual ℝ (V p) :=
  p.1.density •
    (p.1.depth • (innerSL ℝ (profile words).valueL2).comp (K.comp (K.comp (curvature p i))) +
      p.1.depth⁻¹ • (innerSL ℝ (profile words).slopeL2).comp (K.comp (curvature p i)))

private theorem topAtom_apply (p : Point) (i : Fin 2) (v : V p) :
    topAtom p i v = (projectProfiles p v i).top := by
  rw [projectProfiles_curvature, ofSecond_top]
  rfl

private theorem formAtom_apply (p : Point) (words : Words) (i : Fin 2) (v : V p) :
    formAtom p words i v = form p.1 (profile words) (projectProfiles p v i) := by
  rw [projectProfiles_curvature]
  simp only [form, depthCurvature, ofSecond_second, ofSecond_slope, ofSecond_value]
  change (4 * p.1.viscosity / p.1.depth) * inner ℝ (profile words).slopeL2 (K (projectCurvature p v i)) +
    (p.1.viscosity / p.1.depth ^ 3) *
      inner ℝ (depthCurvature p.1.depth (profile words))
        (projectCurvature p v i + p.1.depth ^ 2 • K (K (projectCurvature p v i))) = _
  rw [real_inner_smul_left, inner_smul_right]
  simp only [depthCurvature]
  ring

private theorem massAtom_apply (p : Point) (words : Words) (i : Fin 2) (v : V p) :
    massAtom p words i v = mass p.1 (profile words) (projectProfiles p v i) := by
  rw [projectProfiles_curvature, mass, ofSecond_value, ofSecond_slope]
  rfl

def residualDual (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    StrongDual ℝ (V (actualPhysicalPoint r parameters)) :=
  (∑ i, q r start t i •
    (topAtom (actualPhysicalPoint r parameters) i -
      formAtom (actualPhysicalPoint r parameters) (Meaning.semanticWords r.chart) i)) -
    ∑ i, qDot r i • massAtom (actualPhysicalPoint r parameters) (Meaning.semanticWords r.chart) i

theorem residualDual_apply (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ)
    (v : V (actualPhysicalPoint r parameters)) :
    residualDual r parameters start t v =
      representedResidual r start t (projectProfiles (actualPhysicalPoint r parameters) v) := by
  rw [represented_weak_identity]
  simp only [residualDual, sum_apply, sub_apply, smul_apply, smul_eq_mul,
    topAtom_apply, formAtom_apply, massAtom_apply, coreResidual, phaseResidual, add_zero]
  rfl

theorem residualDual_continuous (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    Continuous (residualDual r parameters start) := by
  have source : Continuous (q r start) :=
    continuous_iff_continuousAt.mpr (fun t => (q_deriv r start t).continuousAt)
  apply Continuous.sub
  · apply continuous_finsetSum
    intro i _
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).continuous.comp source).smul continuous_const
  · exact continuous_const

theorem residualDual_stronglyMeasurable (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    StronglyMeasurable (residualDual r parameters start) := by
  letI : SecondCountableTopologyEither ℝ (StrongDual ℝ (V (actualPhysicalPoint r parameters))) :=
    ⟨Or.inl inferInstance⟩
  exact (residualDual_continuous r parameters start).stronglyMeasurable

private theorem continuous_cell_memLp {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (continuous : Continuous f) (start : ℝ) : MemLp f 2 (cellMeasure start) := by
  letI : SecondCountableTopologyEither ℝ E := ⟨Or.inl inferInstance⟩
  obtain ⟨bound, bounded⟩ := isCompact_Icc.exists_bound_of_continuousOn continuous.continuousOn
  apply MemLp.of_bound continuous.stronglyMeasurable.aestronglyMeasurable bound
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact bounded t ht

theorem residualDual_memLp (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    MemLp (residualDual r parameters start) 2 (cellMeasure start) :=
  continuous_cell_memLp _ (residualDual_continuous r parameters start) start

def rieszHistory (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    V (actualPhysicalPoint r parameters) :=
  (InnerProductSpace.toDual ℝ (V (actualPhysicalPoint r parameters))).symm
    (residualDual r parameters start t)

theorem rieszHistory_norm (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    ‖rieszHistory r parameters start t‖ = ‖residualDual r parameters start t‖ :=
  (InnerProductSpace.toDual ℝ (V (actualPhysicalPoint r parameters))).symm.norm_map _

theorem rieszHistory_evaluation (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    residualDual r parameters start t (rieszHistory r parameters start t) =
      ‖residualDual r parameters start t‖ ^ 2 := by
  rw [← InnerProductSpace.toDual_symm_apply]
  change inner ℝ (rieszHistory r parameters start t) (rieszHistory r parameters start t) = _
  rw [real_inner_self_eq_norm_sq, rieszHistory_norm]

theorem rieszHistory_stronglyMeasurable (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    StronglyMeasurable (rieszHistory r parameters start) :=
  (InnerProductSpace.toDual ℝ (V (actualPhysicalPoint r parameters))).symm.continuous.comp_stronglyMeasurable
    (residualDual_stronglyMeasurable r parameters start)

theorem rieszHistory_memLp (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    MemLp (rieszHistory r parameters start) 2 (cellMeasure start) :=
  (residualDual_memLp r parameters start).congr_norm
    (rieszHistory_stronglyMeasurable r parameters start).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => (rieszHistory_norm r parameters start t).symm))

theorem rieszHistory_action (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start t : ℝ) :
    representedResidual r start t
      (projectProfiles (actualPhysicalPoint r parameters) (rieszHistory r parameters start t)) =
      ‖residualDual r parameters start t‖ ^ 2 := by
  rw [← residualDual_apply, rieszHistory_evaluation]

theorem rieszHistory_admissible (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    MemLp (fun t => ‖rieszHistory r parameters start t‖) 2 (cellMeasure start) ∧
      AEStronglyMeasurable (fun t => representedResidual r start t
        (projectProfiles (actualPhysicalPoint r parameters) (rieszHistory r parameters start t)))
        (cellMeasure start) := by
  refine ⟨(rieszHistory_memLp r parameters start).norm, ?_⟩
  have same : (fun t => representedResidual r start t
      (projectProfiles (actualPhysicalPoint r parameters) (rieszHistory r parameters start t))) =
      (fun t => ‖residualDual r parameters start t‖ ^ 2) := funext (rieszHistory_action r parameters start)
  rw [same]
  exact ((residualDual_continuous r parameters start).norm.pow 2).aestronglyMeasurable

theorem residualDual_integrable_sq (r : free_surface.CellReconstruction)
    (parameters : Success.ParametersAdmitted r.parameters) (start : ℝ) :
    Integrable (fun t => ‖residualDual r parameters start t‖ ^ 2) (cellMeasure start) :=
  (residualDual_memLp r parameters start).norm.integrable_sq

theorem receipt_residualDual_bound
    (owner : free_surface.Producer) (bytes : Slice Std.U8) (receipt : free_surface.CellReceipt)
    (invariant : Success.OwnerInvariant owner)
    (admitted : Admission.PacketAdmitted bytes owner.sequence owner.current.force)
    (meaning : Success.ReceiptMeaning owner bytes receipt) (start : ℝ) :
    let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
    MemLp (residualDual receipt.reconstruction parameters start) 2 (cellMeasure start) ∧
      (∫ t, ‖residualDual receipt.reconstruction parameters start t‖ ^ 2 ∂cellMeasure start) ≤
        (receipt.charge.residual_squared.val : ℝ) / 2 ^ 80 := by
  dsimp only
  let r := receipt.reconstruction
  let parameters := (receipt_bounds owner bytes receipt invariant admitted meaning).parameters
  refine ⟨residualDual_memLp r parameters start, ?_⟩
  have admissible := rieszHistory_admissible r parameters start
  have action := receipt_exact_piece_projected_action owner bytes receipt invariant admitted meaning start
    (projectProfiles (actualPhysicalPoint r parameters)) (fun v => ‖v‖)
    (projectProfiles_contraction _) (rieszHistory r parameters start) admissible.1 admissible.2
  have square : (∫ t, ‖residualDual r parameters start t‖ ^ 2 ∂cellMeasure start) ^ 2 ≤
      ((receipt.charge.residual_squared.val : ℝ) / 2 ^ 80) *
        (∫ t, ‖residualDual r parameters start t‖ ^ 2 ∂cellMeasure start) := by
    simpa only [r, rieszHistory_action, rieszHistory_norm, sq_abs] using action.2
  have positive : 0 ≤ ∫ t, ‖residualDual r parameters start t‖ ^ 2 ∂cellMeasure start :=
    integral_nonneg (fun _ => sq_nonneg _)
  by_cases zero : (∫ t, ‖residualDual r parameters start t‖ ^ 2 ∂cellMeasure start) = 0
  · rw [zero]
    positivity
  · have strict : 0 < ∫ t, ‖residualDual r parameters start t‖ ^ 2 ∂cellMeasure start :=
      lt_of_le_of_ne positive (Ne.symm zero)
    nlinarith

end
end Navier.Semantics.FreeSurfaceSourceDual
