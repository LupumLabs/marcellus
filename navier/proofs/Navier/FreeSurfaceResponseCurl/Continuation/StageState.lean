import Navier.FreeSurfaceResponseCurl.Projection.Basis
import Navier.FreeSurfaceResponseSource.Temporal

/-! Exact modal coordinates for a second prescribed wind cell. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

open Navier.FreeSurfaceResponse Reconstruction
open Navier.FreeSurfaceResponseDetail (Sector)
open NavierFreeSurfaceResponseSource.free_surface.response (Method)

set_option autoImplicit false
set_option warningAsError true

@[ext] structure StageState where
  velocity : Projection.Rate
  height : Fin 3 → Fin 2 → ℚ

abbrev Stages := Fin 2 → StageState

structure StagePair where
  reset : Stages
  radical : Stages

def lastStage (method : Method) : Fin 2 :=
  match method with
  | .BackwardEuler => 0
  | .RadauIIA => 1

def poloidalRow (i : Fin 8) : Fin 17 := ⟨i.val, by omega⟩
def transverseRow (i : Fin 8) : Fin 17 := ⟨8 + i.val, by omega⟩
def heightRow : Fin 17 := 16

inductive RowKind where
  | poloidal : Fin 8 → RowKind
  | transverse : Fin 8 → RowKind
  | height : RowKind

def rowKind (row : Fin 17) : RowKind :=
  if hp : row.val < 8 then .poloidal ⟨row.val, hp⟩
  else if ht : row.val < 16 then .transverse ⟨row.val - 8, by omega⟩
  else .height

@[simp] theorem rowKind_poloidal (i : Fin 8) : rowKind (poloidalRow i) = .poloidal i := by
  simp [rowKind, poloidalRow, i.isLt]

@[simp] theorem rowKind_transverse (i : Fin 8) : rowKind (transverseRow i) = .transverse i := by
  simp [rowKind, transverseRow, show ¬ 8 + i.val < 8 by omega, show 8 + i.val < 16 by omega]

@[simp] theorem rowKind_height : rowKind heightRow = .height := rfl

theorem row_cases (row : Fin 17) :
    (∃ i, row = poloidalRow i) ∨ (∃ i, row = transverseRow i) ∨ row = heightRow := by
  by_cases hp : row.val < 8
  · exact Or.inl ⟨⟨row.val, hp⟩, Fin.ext rfl⟩
  by_cases ht : row.val < 16
  · exact Or.inr (Or.inl ⟨⟨row.val - 8, by omega⟩, Fin.ext (by simp [transverseRow]; omega)⟩)
  · exact Or.inr (Or.inr (Fin.ext (by change row.val = 16; omega)))

def StageState.coordinate (x : StageState) (mode : Fin 3) (row : Fin 17) (phase : Fin 2) : ℚ :=
  if hp : row.val < 8 then x.velocity .poloidal mode phase ⟨row.val, hp⟩
  else if ht : row.val < 16 then x.velocity .transverse mode phase ⟨row.val - 8, by omega⟩
  else x.height mode phase

@[simp] theorem StageState.coordinate_poloidal (x : StageState) (m : Fin 3) (i : Fin 8) (ph : Fin 2) :
    x.coordinate m (poloidalRow i) ph = x.velocity .poloidal m ph i := by
  simp [StageState.coordinate, poloidalRow, i.isLt]

@[simp] theorem StageState.coordinate_transverse (x : StageState) (m : Fin 3) (i : Fin 8) (ph : Fin 2) :
    x.coordinate m (transverseRow i) ph = x.velocity .transverse m ph i := by
  simp [StageState.coordinate, transverseRow, show ¬ 8 + i.val < 8 by omega,
    show 8 + i.val < 16 by omega]

@[simp] theorem StageState.coordinate_height (x : StageState) (m : Fin 3) (ph : Fin 2) :
    x.coordinate m heightRow ph = x.height m ph := rfl

noncomputable section

def StageState.coefficients (x : StageState) (mode : Fin 3) : Coefficients :=
  fun row phase => x.coordinate mode row phase

def carryCoefficients (base radical : StageState) (m : Fin 3) : Coefficients :=
  base.coefficients m + (Real.sqrt 2)⁻¹ • radical.coefficients m

end
end Navier.FreeSurfaceResponseCurl.Continuation
