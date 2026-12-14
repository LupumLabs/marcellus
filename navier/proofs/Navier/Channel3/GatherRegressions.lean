import Navier.Channel3.GatherStokes
import Navier.Channel3.Regressions

/-! Concrete source inverse/thin-wall controls and all-nine nonzero anisotropic
edge losses. Full-step numbers use independently evaluated finite work channels. -/

open Aeneas Aeneas.Std Result Finset
open NavierGrid3Source.cartesian.grid3
open NavierGrid3Source.cartesian.channel3.layout
open scoped NNReal

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

namespace Navier.Channel3.GatherRegressions

open FaceTable Semantics
open Regressions (grid admitted inverseSpacing rates old stages forces pressures field lastValues lastForce rowPressure)
noncomputable section

def firstFace (comp : Fin 3) : Faces grid :=
  ⟨match comp.val with | 0 => 16 | 1 => 73 | _ => 121, by fin_cases comp <;> decide⟩

def nextFace (comp dir : Fin 3) : Faces grid :=
  ⟨match comp.val, dir.val with
    | 0, 0 => 17 | 0, 1 => 19 | 0, _ => 28
    | 1, 0 => 74 | 1, 1 => 76 | 1, _ => 82
    | _, 0 => 122 | _, 1 => 124 | _, _ => 133, by fin_cases comp <;> fin_cases dir <;> decide⟩

private theorem first_word (comp : Fin 3) : wordOfFin grid.faces (firstFace comp) =
    match comp.val with | 0 => 16#usize | 1 => 73#usize | _ => 121#usize := by
  apply UScalar.eq_of_val_eq
  fin_cases comp <;> norm_num [wordOfFin_val, firstFace]

private theorem next_word (comp dir : Fin 3) : wordOfFin grid.faces (nextFace comp dir) =
    match comp.val, dir.val with
      | 0, 0 => 17#usize | 0, 1 => 19#usize | 0, _ => 28#usize
      | 1, 0 => 74#usize | 1, 1 => 76#usize | 1, _ => 82#usize
      | _, 0 => 122#usize | _, 1 => 124#usize | _, _ => 133#usize := by
  apply UScalar.eq_of_val_eq
  fin_cases comp <;> fin_cases dir <;> norm_num [wordOfFin_val, nextFace]

theorem all_nine_forward (comp dir : Fin 3) :
    Viscosity.neighbor grid admitted (firstFace comp) (SourceBridge.axisOf dir) = some (nextFace comp dir) := by
  apply Gather.forward_eq_of_source
  rw [first_word, next_word]
  exact SourceRegressions.all_nine_source_neighbors comp dir

theorem all_nine_backward (comp dir : Fin 3) :
    Gather.backward grid admitted (nextFace comp dir) (SourceBridge.axisOf dir) = some (firstFace comp) :=
  (Gather.forward_iff_backward grid admitted _ _ _).mp (all_nine_forward comp dir)

def indexField (face : Faces grid) : ℝ := face.val

def edge (comp dir : Fin 3) : Viscosity.Links grid :=
  (Viscosity.linkEquivalence grid).symm (dir, firstFace comp)

/-- All directional rates and every velocity component enter nonzero losses. -/
theorem nine_edge_losses (comp dir : Fin 3) :
    (Viscosity.linkRate grid admitted rates (edge comp dir) : ℝ) *
      (indexField (Viscosity.head grid admitted (edge comp dir)) - indexField (Viscosity.tail grid (edge comp dir))) ^ 2 =
      match dir.val with | 0 => 1 / 2 | 1 => 27 / 2 | _ => if comp.val = 1 then 405 / 2 else 360 := by
  have entry : Viscosity.linkEquivalence grid (edge comp dir) = (dir, firstFace comp) :=
    (Viscosity.linkEquivalence grid).apply_symm_apply _
  simp only [Viscosity.linkRate, Viscosity.tail, Viscosity.head, Viscosity.direction, entry,
    all_nine_forward, Option.isSome_some, ↓reduceIte, Option.getD_some]
  fin_cases comp <;> fin_cases dir <;> norm_num [indexField, firstFace, nextFace, rates, SourceBridge.axisOf_number]

theorem nonconstant_dissipation_positive : 0 < (Viscosity.model grid admitted rates).dissipation indexField := by
  let witness := edge (0 : Fin 3) (0 : Fin 3)
  have bounded := single_le_sum (s := (univ : Finset (Viscosity.Links grid)))
    (f := fun link => (Viscosity.linkRate grid admitted rates link : ℝ) *
      (indexField (Viscosity.head grid admitted link) - indexField (Viscosity.tail grid link)) ^ 2)
    (fun link _ => mul_nonneg (Viscosity.linkRate grid admitted rates link).property (sq_nonneg _)) (mem_univ witness)
  have local_value := nine_edge_losses (0 : Fin 3) (0 : Fin 3)
  norm_num only [Fin.val_zero] at local_value
  dsimp only [witness] at bounded
  rw [local_value] at bounded
  have wall_nonnegative : 0 ≤ (Viscosity.model grid admitted rates).wallDissipation indexField :=
    sum_nonneg (fun w _ => mul_nonneg ((Viscosity.model grid admitted rates).wallRate w).property (sq_nonneg _))
  change (1 / 2 : ℝ) ≤ (Viscosity.model grid admitted rates).interiorDissipation indexField at bounded
  unfold Semantics.ChannelViscosity.Model.dissipation
  linarith

theorem nonconstant_gather_work_negative : (∑ face, indexField face * Gather.gather grid admitted rates indexField face) < 0 := by
  rw [Gather.work]
  exact neg_neg_of_pos nonconstant_dissipation_positive

/-- Both lower/upper missing neighbors survive when a component has one row. -/
theorem thin_missing_both (lower : Bool) :
    ChannelLayout3.component_neighbor SourceRegressions.thinOne 0#usize .Y (!lower) = ok none ∧
    ChannelLayout3.component_neighbor SourceRegressions.thinTwo 30#usize .Y (!lower) = ok none := by
  let one : Faces SourceRegressions.thinOne := ⟨0, by decide⟩
  let two : Faces SourceRegressions.thinTwo := ⟨30, by decide⟩
  have one_word : wordOfFin SourceRegressions.thinOne.faces one = 0#usize :=
    UScalar.eq_of_val_eq (by simp only [wordOfFin_val, one, UScalar.ofNatCore_val_eq])
  have two_word : wordOfFin SourceRegressions.thinTwo.faces two = 30#usize :=
    UScalar.eq_of_val_eq (by simp only [wordOfFin_val, two, UScalar.ofNatCore_val_eq])
  have first := (NeighborGeometry.wall_missing SourceRegressions.thinOne SourceRegressions.thin_one_admitted one lower).mpr
    ⟨.Two, by simpa only [one_word] using (SourceRegressions.coincident_walls lower).1⟩
  have second := (NeighborGeometry.wall_missing SourceRegressions.thinTwo SourceRegressions.thin_two_admitted two lower).mpr
    ⟨.One, by simpa only [two_word] using (SourceRegressions.coincident_walls lower).2⟩
  simpa only [one_word, two_word] using And.intro first second

theorem radau_gather_residual_work : GatherStokes.radauResidualWork grid admitted inverseSpacing rates (1 / 6) (1 / 8)
    old stages forces pressures = 14615 / 64 := by
  rw [GatherStokes.radau_work_eq]
  exact Regressions.residual_work_value

theorem backward_gather_residual_work : GatherStokes.backwardResidualWork grid admitted inverseSpacing rates (1 / 6) (1 / 8)
    old (field lastValues) (field lastForce) (rowPressure 2) = 245 / 4 := by
  simpa only [GatherStokes.backwardResidualWork, GatherStokes.backward_residual_eq, Stokes.residualWork] using
    Regressions.backward_residual_work_value

theorem dropping_pressure_fails :
    (65 - 115 / 4 + 2915 / 16 + 0 + 855 / 128 + 855 / 128 - 95 / 32 - 14615 / 64 : ℝ) = 15 / 32 ∧
    (65 - 115 / 4 + 2915 / 16 + 0 + 855 / 128 + 855 / 128 - 95 / 32 - 15 / 32 : ℝ) = 14615 / 64 := by norm_num

theorem zero_gather (face : Faces grid) : Gather.gather grid admitted rates 0 face = 0 := by
  rw [Gather.gather_eq_scatter]
  simp only [Semantics.ChannelViscosity.Model.rhs, Pi.zero_apply, sub_self, mul_zero,
    ite_self, sum_const_zero]

theorem zero_radau_residual (stage : Fin 2) :
    GatherStokes.radauScaledResidual grid admitted inverseSpacing rates (1 / 8) 0 0 0 0 stage = 0 := by
  funext face
  simp [GatherStokes.radauScaledResidual, RadauWork.numerator, zero_gather,
    Semantics.CartesianProjection.Model.gradient]

end
end Navier.Channel3.GatherRegressions
