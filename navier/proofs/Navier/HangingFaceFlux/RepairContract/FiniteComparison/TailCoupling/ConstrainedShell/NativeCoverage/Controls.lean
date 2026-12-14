import Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage.Consequences

/-! Two boundary controls for the native reconstruction. -/

noncomputable section

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage

open Polynomial RectangularSweep RangeCertificate MeasureTheory
open RectangularSweep.Reflection (State square)

/-- This pair of fine tents agrees across its shared horizontal edge, with midpoint value one. -/
def midpointTent : State := singleTensor 1 (1-X) X+singleTensor 3 (1-X) (1-X)

theorem midpointTent_capped : midpointTent ∈ capped 1 :=
  add_mem (single_mem _ (affine_caps 1 le_rfl).2 (affine_caps 1 le_rfl).1)
    (single_mem _ (affine_caps 1 le_rfl).2 (affine_caps 1 le_rfl).2)

theorem midpointTent_ordinary (t : ℝ) (j : Fin 15) (h₉ : j≠9) (h₁₀ : j≠10) :
    Reflection.edges t j midpointTent=0 := by
  change (fun r => Reflection.edges t r midpointTent) j=0
  rw [residuals_actual]
  fin_cases j <;> simp [residuals,midpointTent,view_singleTensor] at *

theorem midpointTent_rejected : view midpointTent 1 0 1=1 ∧ view midpointTent 3 0 0=1 ∧
    view midpointTent 0 1 (1/2)=0 ∧ midpointTent ∉ Reflection.Glued := by
  have lo : view midpointTent 1 0 1=1 := by simp [midpointTent,view_singleTensor]
  have hi : view midpointTent 3 0 0=1 := by simp [midpointTent,view_singleTensor]
  have co : view midpointTent 0 1 (1/2)=0 := by simp [midpointTent,view_singleTensor]
  exact ⟨lo,hi,co,fun hg => one_ne_zero (lo.symm.trans ((midpoint_forced hg).1.trans co))⟩

/-- A quadratic coarse trace carries its nonzero midpoint to both fine halves. -/
theorem quadratic_hanging_control : let q : ℝ[X] := X-X^2
    let u := PhysicalStreamEdges.edgeState q 0
    u ∈ capped 2 ∧ u ∈ Reflection.Glued ∧ Reflection.field u ∈ nativeSpace 1 ∧
    view u 0 1 (1/2)=1/4 ∧ view u 1 0 1=1/4 ∧ view u 3 0 0=1/4 := by
  dsimp only
  have hd : (X-X^2 : ℝ[X]) ∈ degreeLE ℝ 2 := (degreeLE ℝ 2).sub_mem (affine_caps 2 (by decide)).1
    (mem_degreeLE.mpr (by rw [degree_X_pow]; norm_num))
  have h₀ : (X-X^2 : ℝ[X]).eval 0=0 := by norm_num
  have h₁ : (X-X^2 : ℝ[X]).eval 1=0 := by norm_num
  refine ⟨edge_capped (by decide) hd 0,PhysicalStreamEdges.edgeState_glued h₀ h₁ 0,
    PhysicalStreamEdges.edge_native 0 0 hd h₀ h₁,?_,?_,?_⟩ <;> norm_num [view_hanging]
  rfl

/-- One global affine potential with free boundary values. -/
def freeHeight : State := fun _ => ⟨Complex.im,show ContDiff ℝ 1 Complex.im from Complex.imCLM.contDiff⟩

theorem freeHeight_affine (c : Fin 5) (s t : ℝ) :
    view freeHeight c s t=(square (packetCellToSweep c)).bottom+side c*t := rfl

theorem freeHeight_capped : freeHeight ∈ capped 1 := by
  let q (c : Fin 5) : ℝ[X] := C (square (packetCellToSweep c)).bottom+side c • X
  let u : State := ∑ c, singleTensor c 1 (q c)
  have eqn : u=freeHeight := by
    apply view_injective
    ext c s t
    simp [u,view_singleTensor,q,eval_smul,freeHeight_affine]
  rw [← eqn]
  refine Submodule.sum_mem _ fun c _ => single_mem _ (mem_degreeLE.mpr (by simp)) ?_
  exact (degreeLE ℝ 1).add_mem (mem_degreeLE.mpr (degree_C_le.trans (by norm_num)))
    ((degreeLE ℝ 1).smul_mem _ (affine_caps 1 le_rfl).1)

private theorem height_rot (c : Cell) (z : ℂ) : Reflection.rot (freeHeight c) z=1 := by
  change (⟨fderiv ℝ Complex.im z Complex.I,-fderiv ℝ Complex.im z 1⟩ : ℂ)=1
  rw [show Complex.im=Complex.imCLM by rfl,Complex.imCLM.fderiv]
  apply Complex.ext <;> simp

private theorem re_gradient (z : ℂ) : FrozenTrace.gradient Complex.re z=1 := by
  unfold FrozenTrace.gradient
  rw [show Complex.re=Complex.reCLM by rfl,Complex.reCLM.fderiv]
  apply Complex.ext <;> simp

/-- The curl of the globally smooth affine potential is the constant horizontal velocity.
Its pairing with the global horizontal test excludes it from the measured weak kernel. -/
theorem freeHeight_not_native : freeHeight ∉ Reflection.Glued ∧ Reflection.field freeHeight ∉ RT0Weak.weakKernel := by
  constructor
  · intro h
    have z := ((glued_iff _).1 h 0 (by constructor <;> norm_num)).coarseNorth
    rw [freeHeight_affine] at z
    change (0:ℝ)+1*1=0 at z
    norm_num at z
  · intro h
    have test : RT0Weak.gradientField Complex.re Complex.reCLM.contDiff=Reflection.field freeHeight := by
      apply PiLp.ext
      intro c
      apply Lp.ext
      have rot : (Reflection.field freeHeight c : ℂ → ℂ) =ᵐ[volume.restrict (square c).cell]
          Reflection.rot (freeHeight c) := by
        unfold Reflection.field Reflection.fieldCell
        apply MemLp.coeFn_toLp
        have hc := Reflection.rot_continuous (freeHeight c)
        exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
          ((square c).integrable_cell (hc.norm.pow 2).continuousOn)
      filter_upwards [RT0Weak.gradientField_ae Complex.re Complex.reCLM.contDiff c,rot] with z hl hr
      rw [hl,hr,re_gradient,height_rot]
    have hz := (RT0Weak.weakKernel_iff _).1 h Complex.re Complex.reCLM.contDiff
    rw [test,inner_self_eq_zero] at hz
    have hc : Reflection.fieldCell 0 (freeHeight 0)=0 := congrArg (fun v : PatchField => v 0) hz
    have energy := Reflection.cell_energy 0 (freeHeight 0)
    rw [hc,norm_zero,zero_pow (by decide : 2≠0)] at energy
    simp only [height_rot,norm_one,one_pow,(square (0:Cell)).integral_one] at energy
    norm_num [square] at energy

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.TailCoupling.ConstrainedShell.NativeCoverage
