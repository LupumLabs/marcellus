import Navier.FreeSurfaceResponseCurl.Continuation.Rows

/-! A homogeneous wake is the difference of two exact solves of the same
prescribed wind cell. Both limbs carry poloidal velocity, transverse velocity
and elevation in both phases of every retained mode. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake

open Continuation
open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponseSource Capture
open NavierFreeSurfaceResponseSource.free_surface.response (Method)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

def addState (a b : StageState) : StageState := ⟨a.velocity + b.velocity, a.height + b.height⟩

def subState (a b : StageState) : StageState := ⟨a.velocity - b.velocity, a.height - b.height⟩

@[simp] theorem coordinate_add (a b : StageState) (m : Fin 3) (r : Fin 17) (ph : Fin 2) :
    (addState a b).coordinate m r ph = a.coordinate m r ph + b.coordinate m r ph := by
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> simp [addState]

@[simp] theorem coordinate_sub (a b : StageState) (m : Fin 3) (r : Fin 17) (ph : Fin 2) :
    (subState a b).coordinate m r ph = a.coordinate m r ph - b.coordinate m r ph := by
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> simp [subState]

structure SplitState where
  rational : StageState
  inverseRootTwo : StageState

abbrev SplitStages := Fin 2 → SplitState

def SplitState.add (a b : SplitState) : SplitState :=
  ⟨addState a.rational b.rational, addState a.inverseRootTwo b.inverseRootTwo⟩

def SplitState.sub (a b : SplitState) : SplitState :=
  ⟨subState a.rational b.rational, subState a.inverseRootTwo b.inverseRootTwo⟩

def SplitState.coefficients (a : SplitState) (mode : Fin 3) : Coefficients :=
  carryCoefficients a.rational a.inverseRootTwo mode

@[simp] theorem SplitState.coefficients_add (a b : SplitState) (m : Fin 3) :
    (a.add b).coefficients m = a.coefficients m + b.coefficients m := by
  funext r ph
  simp only [SplitState.coefficients, SplitState.add, carryCoefficients, StageState.coefficients,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordinate_add, Rat.cast_add]
  ring

@[simp] theorem SplitState.coefficients_sub (a b : SplitState) (m : Fin 3) :
    (a.sub b).coefficients m = a.coefficients m - b.coefficients m := by
  funext r ph
  simp only [SplitState.coefficients, SplitState.sub, carryCoefficients, StageState.coefficients,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordinate_sub, Rat.cast_sub]
  ring

private theorem stageRateQ_add (method : Method) (dt a b x y z w : ℚ) (j : Fin 2) :
    stageRateQ method dt (a + b) (x + y) (z + w) j =
      stageRateQ method dt a x z j + stageRateQ method dt b y w j := by
  cases method <;> fin_cases j <;> norm_num [stageRateQ] <;> ring

private theorem stageRateQ_sub (method : Method) (dt a b x y z w : ℚ) (j : Fin 2) :
    stageRateQ method dt (a - b) (x - y) (z - w) j =
      stageRateQ method dt a x z j - stageRateQ method dt b y w j := by
  cases method <;> fin_cases j <;> norm_num [stageRateQ] <;> ring

private theorem forceQ_zero (c : WindCell) (m : Fin 3) (r : Fin 17) (ph : Fin 2) :
    forceQ c.parameters (c.frequency m) TractionQ.zero r ph = 0 := by
  rcases row_cases r with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
    simp [forceQ, poloidalForceQ, transverseForceQ, turnedLongitudinalQ, longitudinalQ,
      transverseQ, TractionQ.zero]

theorem fits_add {c : WindCell} {a b : StageState} {x y : Stages}
    (base : c.Fits a x) (delta : c.zeroLoad.Fits b y) :
    c.Fits (addState a b) (fun j => addState (x j) (y j)) := by
  intro m j r ph activeStage activeRow
  have p := base m j r ph activeStage activeRow
  have q := delta m j r ph activeStage activeRow
  rw [WindCell.zeroLoad_load] at q
  simp only [WindCell.rowResidual, stageRate_coordinate] at p q ⊢
  change (∑ col, activeQ c.order col *
      (massQ c.parameters (c.frequency m) col r * _ +
        spatialQ c.parameters (c.frequency m) col r * _)) -
      forceQ c.parameters (c.frequency m) TractionQ.zero r ph = 0 at q
  rw [forceQ_zero, sub_zero] at q
  dsimp only [WindCell.zeroLoad] at q
  simp only [coordinate_add, stageRateQ_add, mul_add, Finset.sum_add_distrib]
  simp only [mul_add, Finset.sum_add_distrib] at p q
  linarith only [p, q]

theorem fits_sub {c : WindCell} {a b : StageState} {x y : Stages}
    (carried : c.Fits a x) (base : c.Fits b y) :
    c.zeroLoad.Fits (subState a b) (fun j => subState (x j) (y j)) := by
  intro m j r ph activeStage activeRow
  have p := carried m j r ph activeStage activeRow
  have q := base m j r ph activeStage activeRow
  rw [WindCell.zeroLoad_load]
  simp only [WindCell.rowResidual, stageRate_coordinate] at p q ⊢
  change (∑ col, activeQ c.order col *
      (massQ c.parameters (c.frequency m) col r * _ +
        spatialQ c.parameters (c.frequency m) col r * _)) -
      forceQ c.parameters (c.frequency m) TractionQ.zero r ph = 0
  rw [forceQ_zero, sub_zero]
  simp only [coordinate_sub, stageRateQ_sub, mul_sub, sub_add_sub_comm, Finset.sum_sub_distrib]
  dsimp only [WindCell.zeroLoad]
  linarith only [p, q]

/-- The original affine load is entirely in the rational limb. -/
def Forced (c : WindCell) (old : SplitState) (stages : SplitStages) : Prop :=
  c.Fits old.rational (fun j => (stages j).rational) ∧
  c.zeroLoad.Fits old.inverseRootTwo (fun j => (stages j).inverseRootTwo)

def Homogeneous (c : WindCell) (old : SplitState) (stages : SplitStages) : Prop :=
  Forced c.zeroLoad old stages

theorem forced_sub {c : WindCell} {a b : SplitState} {x y : SplitStages}
    (carried : Forced c a x) (base : Forced c b y) :
    Homogeneous c (a.sub b) (fun j => (x j).sub (y j)) :=
  ⟨fits_sub carried.1 base.1, fits_sub carried.2 base.2⟩

theorem Homogeneous.add_to_forced {c : WindCell} {a b : SplitState} {x y : SplitStages}
    (delta : Homogeneous c b y) (base : Forced c a x) :
    Forced c (a.add b) (fun j => (x j).add (y j)) :=
  ⟨fits_add base.1 delta.1, fits_add base.2 delta.2⟩

theorem Forced.physical_rows {c : WindCell} {old : SplitState} {stages : SplitStages}
    (fits : Forced c old stages) (m : Fin 3) (stage : Fin 2) (row : Fin 17) (ph : Fin 2)
    (activeStage : stage.val < stageCount c.method) (activeRow : c.ActiveRow row) :
    c.physicalStageRow old.coefficients (fun j => (stages j).coefficients) m stage row ph = 0 :=
  c.fitted_carried_rows old.rational old.inverseRootTwo
    ⟨fun j => (stages j).rational, fun j => (stages j).inverseRootTwo⟩
    fits.1 fits.2 m stage row ph activeStage activeRow

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Wake
