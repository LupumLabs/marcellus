import Max.BackwardEuler.SwitchedQuadraticReadCaptureShape
import Max.BackwardEuler.SwitchedQuadraticReadCaptureScans

/-! # The captured lists of generator shapes, action shapes, and mode actions -/

namespace Max.SwitchedQuadraticReadCapture

open Aeneas Aeneas.Std Result ControlFlow
open MaxSwitchedQuadraticReadSource MaxSwitchedQuadraticReadSource.switched_quadratic_read

set_option autoImplicit false

private abbrev UnitCheck := core.result.Result Unit switched_quadratic_read.Error

private def continueIfOk (q : Result UnitCheck) : Result (Option UnitCheck) := do
  let verdict ← q
  match verdict with
  | .Ok _ => ok none
  | .Err _ => ok (some verdict)

private theorem indexed_checks (n : ℕ) (q : Usize → Result UnitCheck)
    (tick : Usize → Result (Option UnitCheck))
    (inside : ∀ i : Usize, i.val < n → tick i = continueIfOk (q i))
    (run : scan_loop tick 0#usize = ok (.Ok ())) (k : ℕ) (hk : k < n) :
    ∃ i : Usize, i.val = k ∧ q i = ok (.Ok ()) := by
  refine scan_ok n (fun k => ∃ i : Usize, i.val = k ∧ q i = ok (.Ok ()))
    (scan_loop.body tick) ?_ 0#usize run k (Nat.zero_le _) hk
  intro i hi c step
  unfold scan_loop.body at step
  obtain ⟨o, tickRun, step⟩ := bind_ok_iff.mp step
  rw [inside i hi] at tickRun
  obtain ⟨v, row, tickRun⟩ := bind_ok_iff.mp tickRun
  cases v with
  | Ok u =>
    cases tickRun
    exact pass_increment ⟨i, rfl, row⟩ step
  | Err e =>
    cases tickRun
    cases step
    trivial

private theorem generator_shapes_of_ok (tables : Slice Square) (w : Usize)
    (run : check_generator_shapes tables w = ok (.Ok ())) (k : ℕ) (g : Square)
    (hit : tables.val[k]? = some g) : g.numerators.length = w.val := by
  have hk : k < tables.length := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨s, sk, row⟩ := indexed_checks tables.length (check_generator_shape tables w)
    (check_generator_shape_step tables w tables.len)
    (fun i hi => by simp only [check_generator_shape_step, ge_iff_le, UScalar.le_equiv,
      Slice.len_val, not_le.mpr hi, if_false]; rfl) run k hk
  obtain ⟨t, found, length⟩ := bind_ok_iff.mp row
  have atIndex := index_of_ok found
  rw [sk, hit] at atIndex
  cases atIndex
  exact length_of_check_length _ length

private theorem action_shapes_of_ok (tables : Slice Square) (w : Usize)
    (run : check_action_shapes tables w = ok (.Ok ())) (k : ℕ) (g : Square)
    (hit : tables.val[k]? = some g) : g.numerators.length = w.val := by
  have hk : k < tables.length := (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨s, sk, row⟩ := indexed_checks tables.length (check_action_shape tables w)
    (check_action_shape_step tables w tables.len)
    (fun i hi => by simp only [check_action_shape_step, ge_iff_le, UScalar.le_equiv,
      Slice.len_val, not_le.mpr hi, if_false]; rfl) run k hk
  obtain ⟨t, found, length⟩ := bind_ok_iff.mp row
  have atIndex := index_of_ok found
  rw [sk, hit] at atIndex
  cases atIndex
  exact length_of_check_length _ length

theorem shaped_of_check_shapes (m : Model) (b : Basis)
    (run : check_shapes m b = ok (.Ok ())) : Shaped m b :=
  shaped_of_rows m b run (generator_shapes_of_ok m.generators) (action_shapes_of_ok b.actions)

theorem action_of_check_actions (m : Model) (b : Basis) (shape : Shaped m b)
    (run : check_actions m b = ok (.Ok ())) (i : Fin (modeCount m)) (j : Fin (columnCount b))
    (a d : Fin (dimension m)) (g t : Square)
    (hg : m.generators.val[i.val]? = some g) (ht : b.actions.val[i.val]? = some t) :
    ActionAt b g t (dimension m) j a d := by
  let q := check_mode b.columns (m.initial.numerators.len, b.seed.numerators.len) m.generators b.actions
  let tick := check_mode_step b.columns (m.initial.numerators.len, b.seed.numerators.len)
    m.generators b.actions m.generators.len
  obtain ⟨s, si, row⟩ := indexed_checks (modeCount m) q tick (fun k hk => by
    simp only [tick, check_mode_step, ge_iff_le, UScalar.le_equiv, Slice.len_val,
      show ¬m.generators.length ≤ k.val from not_le.mpr hk, if_false]; rfl) run i i.isLt
  exact action_of_check_mode m b shape s g t (si ▸ hg) (si ▸ ht) row j a d

end Max.SwitchedQuadraticReadCapture
