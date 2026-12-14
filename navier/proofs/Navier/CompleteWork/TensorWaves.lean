import Navier.CompleteWork.TensorLeaves

/-! The exact emitted spatial wave catalog, including the doubled y wave
and the generated mode with y wave number four. -/
namespace Navier.CompleteWork.TensorWaves

open Aeneas Aeneas.Std Result NavierCompleteWorkSource
open Navier.Semantics
set_option autoImplicit false

def wave32 (mode : Fin 6) : Fin 2 → Std.I32 :=
  ![![1#i32,0#i32],![0#i32,2#i32],![1#i32,2#i32],
    ![1#i32,(-2)#i32],![2#i32,2#i32],![1#i32,4#i32]] mode

def wave64 (mode : Fin 6) : Fin 2 → Std.I64 :=
  ![![1#i64,0#i64],![0#i64,2#i64],![1#i64,2#i64],
    ![1#i64,(-2)#i64],![2#i64,2#i64],![1#i64,4#i64]] mode

theorem wave64_value (mode : Fin 6) (axis : Fin 2) :
    (wave64 mode axis).val=FreeSurfaceTriadAlgebra.wave mode axis := by
  fin_cases mode <;> fin_cases axis <;> rfl

theorem wave64_not_minimum (mode : Fin 6) (axis : Fin 2) :
    wave64 mode axis≠IScalar.min .I64 := by
  fin_cases mode <;> fin_cases axis <;> simp [wave64] <;> scalar_tac

theorem wave64_natAbs_le_four (mode : Fin 6) (axis : Fin 2) :
    (wave64 mode axis).val.natAbs≤4 := by
  fin_cases mode <;> fin_cases axis <;> decide +kernel

theorem wave_row (mode : Fin 6) :
    Array.index_usize free_surface.complete_work.WAVES (ModeLeaves.wordOfFin 6#usize mode)=
      ok (Arrays.ofFn 2#usize (wave32 mode)) := by
  unfold free_surface.complete_work.WAVES
  fin_cases mode <;> rfl

theorem wave_entry (mode : Fin 6) (axis : Fin 2) :
    Array.index_usize (Arrays.ofFn 2#usize (wave32 mode)) (ModeLeaves.wordOfFin 2#usize axis)=
      ok (wave32 mode axis) := by
  fin_cases mode <;> fin_cases axis <;> rfl

theorem wave_lift (mode : Fin 6) (axis : Fin 2) :
    lift (core.convert.num.FromI64I32.from (wave32 mode axis))=ok (wave64 mode axis) := by
  fin_cases mode <;> fin_cases axis <;> rfl

theorem word_castSucc (index : Fin 2) :
    ModeLeaves.wordOfFin 2#usize index=ModeLeaves.wordOfFin 3#usize index.castSucc := by
  rfl

theorem wave_entry_horizontal (mode : Fin 6) (axis : Fin 2) :
    Array.index_usize (Arrays.ofFn 2#usize (wave32 mode))
      (ModeLeaves.wordOfFin 3#usize axis.castSucc)=ok (wave32 mode axis) := by
  rw [←word_castSucc]
  exact wave_entry mode axis

end Navier.CompleteWork.TensorWaves
