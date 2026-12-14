import Navier.VelocityMemorySource.VelocityDescriptor
import Navier.ReciprocalGraphDecisionSource.Meaning

/-! The wave selection and signed source factors from the native descriptor. -/

namespace NavierVelocityMemorySource

open Aeneas Aeneas.Std Result
open NavierReciprocalGraphDecisionSource (inverseCoefficient inverse_words)

set_option autoImplicit false
set_option warningAsError true

def Added (nx ny : Std.I32) : Prop := (nx.val = 1 ∨ nx.val = 2) ∧ ny.val = 4

instance (nx ny : Std.I32) : Decidable (Added nx ny) :=
  inferInstanceAs (Decidable ((nx.val = 1 ∨ nx.val = 2) ∧ ny.val = 4))

theorem added_words : ADDED_VELOCITY_WAVES = Array.make 2#usize
    [Array.make 2#usize [1#i32, 4#i32], Array.make 2#usize [2#i32, 4#i32]] := by
  rw [ADDED_VELOCITY_WAVES]

def keeps (nx ny : Std.I32) (resetFirst resetSecond : Bool) : Bool :=
  !((resetFirst && decide (nx.val = 1 ∧ ny.val = 4)) ||
    (resetSecond && decide (nx.val = 2 ∧ ny.val = 4)))

/-- Every input is classified, including either signed endpoint of i32. -/
theorem keep_velocity_call (nx ny : Std.I32) (resetFirst resetSecond : Bool) :
    keep_velocity_pair nx ny resetFirst resetSecond = ok (keeps nx ny resetFirst resetSecond) := by
  have x1 : nx = 1#i32 ↔ nx.val = 1 := ⟨fun h => h ▸ rfl, fun h => IScalar.eq_imp nx 1#i32 h⟩
  have x2 : nx = 2#i32 ↔ nx.val = 2 := ⟨fun h => h ▸ rfl, fun h => IScalar.eq_imp nx 2#i32 h⟩
  have y4 : ny = 4#i32 ↔ ny.val = 4 := ⟨fun h => h ▸ rfl, fun h => IScalar.eq_imp ny 4#i32 h⟩
  let first := Array.make 2#usize [1#i32, 4#i32]
  let second := Array.make 2#usize [2#i32, 4#i32]
  have read0 : ADDED_VELOCITY_WAVES.index_usize 0#usize = ok first := by rw [added_words]; rfl
  have read1 : ADDED_VELOCITY_WAVES.index_usize 1#usize = ok second := by rw [added_words]; rfl
  have fx : first.index_usize 0#usize = ok 1#i32 := rfl
  have fy : first.index_usize 1#usize = ok 4#i32 := rfl
  have sx : second.index_usize 0#usize = ok 2#i32 := rfl
  have sy : second.index_usize 1#usize = ok 4#i32 := rfl
  simp only [keep_velocity_pair, read0, read1, bind_tc_ok, fx, fy, sx, sy, x1, x2, y4, keeps]
  cases resetFirst <;> cases resetSecond <;> by_cases first : nx.val = 1 <;>
    by_cases second : nx.val = 2 <;> by_cases last : ny.val = 4 <;> simp [first, second, last]

theorem added_wave_call (nx ny : Std.I32) :
    added_velocity_wave nx ny = ok (decide (Added nx ny)) := by
  rw [added_velocity_wave]
  simp only [keep_velocity_call, bind_tc_ok, keeps, Bool.true_and, Added]
  by_cases first : nx.val = 1 <;> by_cases second : nx.val = 2 <;>
    by_cases last : ny.val = 4 <;> simp [first, second, last]

def initialFactorWord (j : Fin 2) : Std.I64 := if j = 0 then 2#i64 else (-2)#i64

theorem initial_factor_call (j : Fin 2) :
    initial_velocity_factor (decide (j = 1)) = ok (initialFactorWord j) := by
  fin_cases j <;> rfl

theorem initial_factor_rows (j : Fin 2) :
    (initialFactorWord j).val = ∑ k : Fin 2, inverseCoefficient j k := by
  fin_cases j <;> norm_num [initialFactorWord, Fin.sum_univ_two, inverse_words.1, inverse_words.2.1,
    inverse_words.2.2.1, inverse_words.2.2.2]

end NavierVelocityMemorySource
