import Navier.Channel3AccuracySource.Funs
import Navier.Channel3.Certificate.StageResidual

/-! The actual integer descriptor supplies the finite stage numerator.
Only active stages are compared; the BE native helpers retain their separate
inactive-index behavior. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.Channel3.Certificate.SourceTemporal

open StageAlgebra
open NavierChannel3AccuracySource.cartesian.channel3 (ChannelMethod3)
open NavierChannel3AccuracySource.cartesian.channel3.temporal (Temporal3)

def method : ChannelMethod3 → Method
  | .BackwardEuler => .backwardEuler
  | .RadauIIA => .radau

/-- This value is selected from the actual generated descriptor call. -/
def descriptor (m : ChannelMethod3) : Temporal3 :=
  eval_global (NavierChannel3AccuracySource.cartesian.channel3.temporal.ChannelMethod3.descriptor m)
    (by cases m <;> rfl)

theorem descriptor_call (m : ChannelMethod3) :
    NavierChannel3AccuracySource.cartesian.channel3.temporal.ChannelMethod3.descriptor m =
      ok (descriptor m) := by cases m <;> rfl

theorem count_contact (m : ChannelMethod3) : (descriptor m).stages.val = count (method m) := by
  cases m <;> rfl

theorem scale_contact (m : ChannelMethod3) :
    ((descriptor m).scale.val : ℝ) = StageResidual.sigma (method m) := by
  cases m with
  | BackwardEuler => change ((1 : ℤ) : ℝ) = 1; norm_num
  | RadauIIA => change ((2 : ℤ) : ℝ) = 2; norm_num

def stageWord (m : ChannelMethod3) (stage : Fin (count (method m))) : Usize :=
  Usize.ofNatCore stage.val (by
    have bound : stage.val < 2 := stage.isLt.trans_le (by cases m <;> decide)
    scalar_tac)

def columnWord (column : Fin 2) : Usize :=
  Usize.ofNatCore column.val (by have := column.isLt; scalar_tac)

@[simp] theorem stageWord_val (m : ChannelMethod3) (stage : Fin (count (method m))) :
    (stageWord m stage).val = stage.val := rfl

def entry (m : ChannelMethod3) (stage : Fin (count (method m))) (column : Fin 2) : I16 :=
  (descriptor m).matrix.val[stage.val]!.val[column.val]!

def source (m : ChannelMethod3) (stage : Fin (count (method m))) : I16 :=
  (descriptor m).source.val[stage.val]!

theorem coefficient_call (m : ChannelMethod3) (stage : Fin (count (method m))) (column : Fin 2) :
    Temporal3.coefficient (descriptor m) (stageWord m stage) (columnWord column) =
      ok (entry m stage column) := by
  cases m <;> fin_cases stage <;> fin_cases column <;> rfl

theorem source_call (m : ChannelMethod3) (stage : Fin (count (method m))) :
    Temporal3.impl.source (descriptor m) (stageWord m stage) = ok (source m stage) := by
  cases m <;> fin_cases stage <;> rfl

theorem coefficient_bound (m : ChannelMethod3) (stage : Fin (count (method m))) (column : Fin 2) :
    (entry m stage column).val.natAbs ≤ 9 := by
  cases m <;> fin_cases stage <;> fin_cases column <;> decide

def velocities (m : ChannelMethod3) (grid : NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3)
    (first second : FaceTable.Faces grid → ℝ) : Stages (method m) grid :=
  fun stage => if stage.val = 0 then first else second

theorem numerator_contact (m : ChannelMethod3)
    (grid : NavierGrid3Source.cartesian.channel3.layout.ChannelLayout3)
    (old first second : FaceTable.Faces grid → ℝ) (stage : Fin (count (method m))) (face : FaceTable.Faces grid) :
    (entry m stage 0).val * first face + (entry m stage 1).val * second face -
      (source m stage).val * old face =
    StageResidual.numerator (method m) grid old (velocities m grid first second) stage face := by
  cases m with
  | BackwardEuler =>
    fin_cases stage
    change ((1 : ℤ) : ℝ) * first face + ((0 : ℤ) : ℝ) * second face -
      ((1 : ℤ) : ℝ) * old face = first face - old face
    norm_num
  | RadauIIA =>
    fin_cases stage
    · change ((3 : ℤ) : ℝ) * first face + ((1 : ℤ) : ℝ) * second face -
        ((4 : ℤ) : ℝ) * old face = 3 * first face + second face - 4 * old face
      norm_num
    · change (((-9) : ℤ) : ℝ) * first face + ((5 : ℤ) : ℝ) * second face -
        (((-4) : ℤ) : ℝ) * old face = -9 * first face + 5 * second face + 4 * old face
      norm_num

theorem quadrature_contact (m : ChannelMethod3) (stage : Fin (count (method m))) :
    (((descriptor m).weights.val[stage.val]!).val : ℝ) /
      ((descriptor m).weight_denominator.val : ℝ) = weight (method m) stage := by
  cases m with
  | BackwardEuler =>
    fin_cases stage
    change ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1
    norm_num
  | RadauIIA =>
    fin_cases stage
    · change ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 3 / 4
      norm_num
    · change ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4
      norm_num

end Navier.Channel3.Certificate.SourceTemporal
