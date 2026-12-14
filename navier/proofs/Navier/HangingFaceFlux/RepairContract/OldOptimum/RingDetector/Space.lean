import Navier.HangingFaceFlux.RepairContract.OldOptimum.Patch

/-! RT₀ parent trials with one load and matching internal normals. -/

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum.RingDetector

open PhysicalRT0
open TargetGap (Child Field)
open FiniteComparison.SplitRT0 (cellDivergence horizontalComponent verticalComponent)

noncomputable section

private def constraints : Coeff →ₗ[ℝ] (Child → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) where
  toFun u := (fun c => cellDivergence u c.1 c.2 - cellDivergence u 0 0,
    fun j => horizontalComponent u 0 j 1 - horizontalComponent u 1 j (-1),
    fun i => verticalComponent u i 0 1 - verticalComponent u i 1 (-1))
  map_add' u v := by
    ext <;> simp [cellDivergence, horizontalComponent, verticalComponent] <;> ring
  map_smul' t u := by
    ext <;> simp [cellDivergence, horizontalComponent, verticalComponent, smul_eq_mul] <;> ring

/-- Admissibility on the parent is linear when the common load and outer traces may vary. -/
def PatchSpace : Submodule ℝ Coeff := LinearMap.ker constraints

def patchData (u : Coeff) : Data :=
  ⟨fun _ => cellDivergence u 0 0, fun j => horizontalComponent u 0 j (-1),
   fun j => horizontalComponent u 1 j 1, fun i => verticalComponent u i 0 (-1),
   fun i => verticalComponent u i 1 1⟩

theorem admits_patchData_iff (u : Coeff) : Admits (patchData u) u ↔ u ∈ PatchSpace := by
  constructor
  · intro h
    apply LinearMap.mem_ker.mpr
    ext c
    · exact sub_eq_zero.mpr (h.source c.1 c.2)
    · exact sub_eq_zero.mpr (h.internalX c)
    · exact sub_eq_zero.mpr (h.internalY c)
  · intro h
    have hz := LinearMap.mem_ker.mp h
    exact ⟨fun i j => sub_eq_zero.mp (congrArg (fun v => v.1 (i, j)) hz),
      fun j => sub_eq_zero.mp (congrArg (fun v => v.2.1 j) hz),
      fun i => sub_eq_zero.mp (congrArg (fun v => v.2.2 i) hz),
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem patchData_eq {d : Data} {u : Coeff} {f : ℝ} (h : Admits d u)
    (hf : ∀ c, d.source c = f) : patchData u = d := by
  cases d
  simp only [patchData, Data.mk.injEq]
  exact ⟨funext fun c => (h.source 0 0).trans ((hf (0, 0)).trans (hf c).symm),
    funext h.west, funext h.east, funext h.south, funext h.north⟩

private def coarsenPatch : Coeff →ₗ[ℝ] Coeff where
  toFun u := (averagedFaces (patchData u)).parent.restrict
  map_add' u v := by
    funext i
    fin_cases i <;>
      norm_num [ParentRT0.restrict, Faces.parent, averagedFaces, halfMean, patchData,
        horizontalComponent, verticalComponent] <;> ring
  map_smul' t u := by
    funext i
    fin_cases i <;>
      norm_num [ParentRT0.restrict, Faces.parent, averagedFaces, halfMean, patchData,
        horizontalComponent, verticalComponent, smul_eq_mul] <;> ring

def patchField : PatchSpace →ₗ[ℝ] Field :=
  (Fintype.linearCombination ℝ fluxBasis).comp PatchSpace.subtype

def patchDefect : PatchSpace →ₗ[ℝ] Field :=
  patchField - (Fintype.linearCombination ℝ fluxBasis).comp (coarsenPatch.comp PatchSpace.subtype)

@[simp] theorem patchField_apply (u : PatchSpace) : patchField u = fluxField u :=
  synthesis_fluxBasis _

@[simp] theorem patchDefect_apply (u : PatchSpace) :
    patchDefect u = fluxField u - fluxField (averagedFaces (patchData u)).parent.restrict := by
  exact congrArg₂ (· - ·) (synthesis_fluxBasis _) (synthesis_fluxBasis _)

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum.RingDetector
