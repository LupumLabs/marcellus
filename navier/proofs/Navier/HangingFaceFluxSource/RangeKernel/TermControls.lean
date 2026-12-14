import Navier.HangingFaceFluxSource.RangeKernel.TermChecked

/-!
# Controls for shifts, casts and forms

Shifts and casts each have a control on which the Aeneas model returns `ok` with a value that the
checker refuses. Forms have a control on which the box route refuses and the form nodes accept.
Each new node has an input at each end of its range that the checker accepts, with that value.

* Shifts: `shl_overflow_control` (`1 <<< 127` in `i128`), `shl_amount_control` (an amount equal to
  the width), `shl_huge_amount_control` (the amount `2 ^ 32 - 1`, refused before any power, also
  as the lower end of a reversed amount box),
  `shl_width_i8` (amounts `7` and `8` in `i8`), `shl_low_end` (`-1 <<< 127`, the least `i128`)
  and `shl_high_end` (`i128::MAX <<< 0`).
* Casts: `hcast_minus_one_control` (`-1 as u128`), `hcast_ends` (`0` and `i128::MAX`),
  `cast_narrow_control` (`2 ^ 31 as i32`) and `cast_narrow_ends` (the least and largest `i32`).
* Forms: `form_box_control` (a clamped product that the box route refuses and the form nodes
  accept), `form_step_i8` (a form whose value fits `i8` while its first square does not),
  `form_ends` (both ends of both forms on `[-2 ^ 62, 2 ^ 62]`) and `form_high_end_exec`.

Statements that name `<<<`, `IScalar.hcast`, `IScalar.cast` or `Term.exec` are about the Aeneas
model.
-/

open Aeneas Aeneas.Std Result WP

namespace Navier.HangingFaceFluxSource.RangeKernel.Term.Controls

/-! ## Shifts -/

/-- `1 <<< 127` in `i128`, with an unsigned and with a signed amount, and as the shift node on the
amount word `127`: in the Aeneas model all three return `ok` with the negative value `-2 ^ 127`.
The checker refuses the shift node, by `run` and by `fits`. -/
theorem shl_overflow_control :
    (∃ z : I128, (1#i128 <<< 127#u8) = ok z ∧ z.val = -2 ^ 127) ∧
      (∃ z : I128, (1#i128 <<< 127#i32) = ok z ∧ z.val = -2 ^ 127) ∧
      (∃ z, exec (fun _ => 127#i128) (.shl (.const 1) 0) = ok z ∧ z.val = -2 ^ 127) ∧
      run 128 (fun _ => 127) (.shl (.const 1) 0) = none ∧
      fits 128 (fun _ => ⟨127, 127⟩) (.shl (.const 1) 0) = false := by
  obtain ⟨z, call, value, _⟩ :=
    spec_imp_exists (IScalar.ShiftLeft_spec 1#i128 127#u8 (by decide))
  obtain ⟨z', call', value', _⟩ :=
    spec_imp_exists (IScalar.ShiftLeft_IScalar_spec 1#i128 127#i32 (by decide) (by decide))
  obtain ⟨z'', call'', value'', _⟩ :=
    spec_imp_exists (IScalar.ShiftLeft_IScalar_spec 1#i128 127#i128 (by decide) (by decide))
  refine ⟨⟨z, call, ?_⟩, ⟨z', call', ?_⟩, ⟨z'', ?_, ?_⟩, by decide +kernel, by decide +kernel⟩
  · rw [value]
    decide
  · rw [value']
    decide
  · simp only [exec, tryMk_ofInt (ty := .I128) 1 (by decide), bind_tc_ok]
    exact call''
  · rw [value'']
    decide

/-- An amount equal to the width: the Aeneas shift fails with `integerOverflow`, and the checker
refuses the shift node even on zero, whose value lies in the word. -/
theorem shl_amount_control :
    (0#i128 <<< 128#i32) = fail .integerOverflow ∧
      run 128 (fun _ => 128) (.shl (.const 0) 0) = none := by
  refine ⟨shiftLeft_of_wide _ _ (by decide) (by decide), by decide +kernel⟩

/-- The amount `2 ^ 32 - 1`: the Aeneas shift by that `u32` amount fails with `integerOverflow`.
The checker refuses the shift node by `run`, by `fits` on the amount box `[0, 2 ^ 32 - 1]`, and
by `fits` on the reversed amount box with lower end `2 ^ 32 - 1` and upper end `0`, each before
any power. -/
theorem shl_huge_amount_control :
    (1#i128 <<< 4294967295#u32) = fail .integerOverflow ∧
      run 128 (fun _ => 4294967295) (.shl (.const 1) 0) = none ∧
      fits 128 (fun _ => ⟨0, 4294967295⟩) (.shl (.const 1) 0) = false ∧
      fits 128 (fun _ => ⟨4294967295, 0⟩) (.shl (.const 1) 0) = false :=
  ⟨shiftLeft_uscalar_of_wide _ _ (by decide), by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The width boundary in `i8`: the amount `7` shifts `-1` to `-128`, the least `i8`, and the
amount `8` fails. In the Aeneas model the first returns `ok` with `-128` and the second fails
with `integerOverflow`; the checker returns `-128` for the first, refuses the second, and its
`fits` accepts the amount box `[0, 7]` and refuses `[0, 8]`. -/
theorem shl_width_i8 :
    (∃ z : I8, ((-1)#i8 <<< 7#u8) = ok z ∧ z.val = -128) ∧
      (0#i8 <<< 8#u8) = fail .integerOverflow ∧
      run 8 (fun _ => 7) (.shl (.const (-1)) 0) = some (-128) ∧
      run 8 (fun _ => 8) (.shl (.const 0) 0) = none ∧
      fits 8 (fun _ => ⟨0, 7⟩) (.shl (.const (-1)) 0) = true ∧
      fits 8 (fun _ => ⟨0, 8⟩) (.shl (.const 0) 0) = false := by
  obtain ⟨z, call, value, _⟩ :=
    spec_imp_exists (IScalar.ShiftLeft_spec (-1)#i8 7#u8 (by decide))
  refine ⟨⟨z, call, ?_⟩, shiftLeft_uscalar_of_wide _ _ (by decide), by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [value]
  decide

/-- The low end of the shift node in `i128`: `-1 <<< 127` is `-2 ^ 127`, the least `i128`. The
checker returns it, and the Aeneas model returns `ok` with that value. -/
theorem shl_low_end :
    run 128 (fun _ => 127) (.shl (.const (-1)) 0) = some (-2 ^ 127) ∧
      ∃ z, exec (fun _ => 127#i128) (.shl (.const (-1)) 0) = ok z ∧ z.val = -2 ^ 127 :=
  ⟨by decide +kernel, exec_of_run (by decide +kernel)⟩

/-- The high end of the shift node in `i128`: `i128::MAX <<< 0` keeps `2 ^ 127 - 1`. The checker
returns it, and the Aeneas model returns `ok` with that value. -/
theorem shl_high_end :
    run 128 (fun _ => 0) (.shl (.const (2 ^ 127 - 1)) 0) = some (2 ^ 127 - 1) ∧
      ∃ z, exec (fun _ => 0#i128) (.shl (.const (2 ^ 127 - 1)) 0) = ok z ∧
        z.val = 2 ^ 127 - 1 :=
  ⟨by decide +kernel, exec_of_run (by decide +kernel)⟩

/-! ## Casts -/

/-- Every input box is `[0, 0]`. The cast controls read only literals. -/
def anyEnv (_ : ℕ) : Box := ⟨0, 0⟩

/-- `-1 as u128`: the Aeneas cast returns `ok` with `u128::MAX = 2 ^ 128 - 1`. The checker
refuses the cast. -/
theorem hcast_minus_one_control :
    (∃ z : U128, lift (IScalar.hcast .U128 (-1)#i128) = ok z ∧ (z.val : ℤ) = 2 ^ 128 - 1) ∧
      castFits 128 (unsignedBox .U128) anyEnv (.const (-1)) = false :=
  ⟨⟨_, rfl, by decide⟩, by decide +kernel⟩

/-- The ends of `i128 as u128` that keep their value, `0` and `i128::MAX`: the Aeneas cast keeps
both and the checker accepts both. -/
theorem hcast_ends :
    ((IScalar.hcast .U128 0#i128).val : ℤ) = 0 ∧
      ((IScalar.hcast .U128 (2 ^ 127 - 1)#i128).val : ℤ) = 2 ^ 127 - 1 ∧
      castFits 128 (unsignedBox .U128) anyEnv (.const 0) = true ∧
      castFits 128 (unsignedBox .U128) anyEnv (.const (2 ^ 127 - 1)) = true :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

/-- `2 ^ 31 as i32`: the Aeneas cast returns the value `-2 ^ 31`. The checker refuses the cast. -/
theorem cast_narrow_control :
    (IScalar.cast .I32 (2 ^ 31)#i128).val = -2 ^ 31 ∧
      castFits 128 (wordBox .I32) anyEnv (.const (2 ^ 31)) = false :=
  ⟨by decide, by decide +kernel⟩

/-- The ends of `i128 as i32` that keep their value, `-2 ^ 31` and `2 ^ 31 - 1`: the Aeneas cast
keeps both and the checker accepts both. -/
theorem cast_narrow_ends :
    (IScalar.cast .I32 (-2 ^ 31)#i128).val = -2 ^ 31 ∧
      (IScalar.cast .I32 (2 ^ 31 - 1)#i128).val = 2 ^ 31 - 1 ∧
      castFits 128 (wordBox .I32) anyEnv (.const (-2 ^ 31)) = true ∧
      castFits 128 (wordBox .I32) anyEnv (.const (2 ^ 31 - 1)) = true :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel⟩

/-! ## Forms -/

/-- `12 * 12 - 12 * 6 + 6 * 6 = 108` lies in `i8`, but its first step `12 * 12 = 144` does not.
The checker refuses the form node in `i8`, and in the Aeneas model the five steps fail with
`integerOverflow` at that square. -/
theorem form_step_i8 :
    formValue true 12 6 = 108 ∧ (Box.signed 8).Mem 108 ∧
      run 8 (fun _ => 0) (.form true (.const 12) (.const 6)) = none ∧
      exec (fun _ => 0#i8) (.form true (.const 12) (.const 6)) = fail .integerOverflow := by
  have square : (12#i8 * 12#i8 : Result I8) = fail .integerOverflow := by
    rw [mul_eq_tryMk]
    exact tryMk_of_not_mem (by decide)
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  simp only [exec, tryMk_ofInt (ty := .I8) 12 (by decide), tryMk_ofInt (ty := .I8) 6 (by decide),
    bind_tc_ok, square, bind_tc_fail]

/-- Inputs `0` to `3` in `[-3 · 2 ^ 46, 3 · 2 ^ 46]`, input `4` in
`[0, 72 · 4 ^ 12 · (2 ^ 32 - 1) ^ 2]`, and every input from `5` on in the `u16` box
`[0, 65535]`. -/
def gapEnv (i : ℕ) : Box :=
  if i < 4 then ⟨-3 * 2 ^ 46, 3 * 2 ^ 46⟩
  else if i = 4 then ⟨0, 72 * 4 ^ 12 * (2 ^ 32 - 1) ^ 2⟩ else ⟨0, 65535⟩

/-- Two forms `a * a - a * b + b * b`, on inputs `0, 1` and `2, 3`, written with products. -/
def gapProducts : Expr :=
  (.var 0 * .var 0 - .var 0 * .var 1 + .var 1 * .var 1) +
    (.var 2 * .var 2 - .var 2 * .var 3 + .var 3 * .var 3)

/-- The same two forms as form nodes. -/
def gapForms : Term := .form true (.var 0) (.var 1) + .form true (.var 2) (.var 3)

/-- `factor * factor * max 0 (input 4 - gap)`, with the gap written with products. -/
def clampedProducts : Expr := .var 5 * .var 5 * .pos (.var 4 - gapProducts)

/-- `factor * factor * max 0 (input 4 - gap)`, with the gap written with form nodes. -/
def clampedForms : Term := .var 5 * .var 5 * .pos (.var 4 - gapForms)

/-- On `gapEnv` the box of the gap written with products has a negative lower end, and the box
route refuses the clamped product in `i128`. With form nodes the gap's lower end is zero and the
clamped product fits `i128`. -/
theorem form_box_control :
    (RangeKernel.bound gapEnv gapProducts).lo < 0 ∧
      RangeKernel.fits (Box.signed 128) gapEnv clampedProducts = false ∧
      (Term.bound gapEnv gapForms).lo = 0 ∧
      Term.fits 128 gapEnv clampedForms = true := by
  decide +kernel

/-- Every input box is `[-2 ^ 62, 2 ^ 62]`. -/
def formEnv (_ : ℕ) : Box := ⟨-2 ^ 62, 2 ^ 62⟩

/-- On `formEnv` both forms have the interval `[0, 3 · 2 ^ 124]` and fit `i128`. Both ends are
values that the checker returns: `0` at `(0, 0)`, and `3 · 2 ^ 124` at `(2 ^ 62, 2 ^ 62)` for
the sum and at `(2 ^ 62, -2 ^ 62)` for the difference. -/
theorem form_ends :
    Term.bound formEnv (.form false (.var 0) (.var 1)) = ⟨0, 3 * 2 ^ 124⟩ ∧
      Term.bound formEnv (.form true (.var 0) (.var 1)) = ⟨0, 3 * 2 ^ 124⟩ ∧
      Term.fits 128 formEnv (.form false (.var 0) (.var 1)) = true ∧
      Term.fits 128 formEnv (.form true (.var 0) (.var 1)) = true ∧
      run 128 (fun _ => 0) (.form false (.var 0) (.var 1)) = some 0 ∧
      run 128 (fun _ => 0) (.form true (.var 0) (.var 1)) = some 0 ∧
      run 128 (fun _ => 2 ^ 62) (.form false (.var 0) (.var 1)) =
        some (3 * 2 ^ 124) ∧
      run 128 (fun i => if i = 0 then 2 ^ 62 else -2 ^ 62)
        (.form true (.var 0) (.var 1)) = some (3 * 2 ^ 124) := by
  decide +kernel

/-- The high end of the sum form in the Aeneas model: on the words `2 ^ 62` the five checked steps
return `ok` with `3 · 2 ^ 124`. -/
theorem form_high_end_exec :
    ∃ z, exec (fun _ => (2 ^ 62)#i128) (.form false (.var 0) (.var 1)) = ok z ∧
      z.val = 3 * 2 ^ 124 :=
  exec_of_run (by decide +kernel)

end Navier.HangingFaceFluxSource.RangeKernel.Term.Controls
