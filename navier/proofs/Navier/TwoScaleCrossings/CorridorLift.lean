import Navier.TwoScaleCrossings.Corridor

/-! Extend retained potentials through a certified path without changing them elsewhere. -/

namespace Navier.TwoScaleCrossings.Corridor

open GroundedPotential

variable {Cell : Type*} {graph : Graph Cell} {n : ℕ}

def IsInterior (path : Corridor graph n) (p : Cell) : Prop :=
  ∃ i : Fin n, path.cell i.castSucc.succ = p

theorem start_retained (path : Corridor graph n) : ¬ path.IsInterior path.start := by
  rintro ⟨i, equality⟩
  have indices := congrArg Fin.val (path.simple equality)
  change i.val + 1 = 0 at indices
  omega

theorem finish_retained (path : Corridor graph n) : ¬ path.IsInterior path.finish := by
  rintro ⟨i, equality⟩
  have indices := congrArg Fin.val (path.simple equality)
  change i.val + 1 = n + 1 at indices
  omega

noncomputable def liftInterior (path : Corridor graph n) (u : Cell → ℝ) (p : Cell) : ℝ := by
  classical
  exact if inside : path.IsInterior p then
    u path.start - ((Classical.choose inside).val + 1 : ℝ) * path.current u
  else u p

theorem lift_retained (path : Corridor graph n) (u : Cell → ℝ) {p : Cell}
    (kept : ¬ path.IsInterior p) : path.liftInterior u p = u p := by
  simp [liftInterior, kept]

private theorem lift_current (path : Corridor graph n) (u : Cell → ℝ) :
    path.current (path.liftInterior u) = path.current u := by
  rw [current, path.lift_retained u path.start_retained, path.lift_retained u path.finish_retained]
  rfl

theorem lift_linear (path : Corridor graph n) (u : Cell → ℝ) (j : Fin (n + 2)) :
    path.liftInterior u (path.cell j) = u path.start - (j.val : ℝ) * path.current u := by
  refine Fin.cases ?_ (fun k => Fin.lastCases ?_ (fun i => ?_) k) j
  · simpa [start] using path.lift_retained u path.start_retained
  · rw [Fin.succ_last]
    change path.liftInterior u path.finish = u path.start - ((n + 1 : ℕ) : ℝ) * path.current u
    rw [path.lift_retained u path.finish_retained, current]
    have nonzero : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [mul_comm ((n + 1 : ℕ) : ℝ), div_mul_cancel₀ _ nonzero]
    ring
  · let k : Fin (n + 2) := i.castSucc.succ
    have inside : path.IsInterior (path.cell k) := ⟨i, rfl⟩
    change path.liftInterior u (path.cell k) = u path.start - (k.val : ℝ) * path.current u
    rw [liftInterior, dif_pos inside]
    have pos := congrArg Fin.val (path.simple (Classical.choose_spec inside))
    change (Classical.choose inside).val + 1 = k.val at pos
    rw [← pos, Nat.cast_succ]

theorem lift_balances_interior (path : Corridor graph n) (u : Cell → ℝ) :
    path.InteriorRows (path.liftInterior u) := by
  apply (path.interior_rows_iff_linear _).2
  intro j
  rw [path.lift_linear, path.lift_retained u path.start_retained, path.lift_current]

/-- The unique lift agrees with the retained values and solves every eliminated original row. -/
theorem lift_unique (path : Corridor graph n) (u : Cell → ℝ) :
    ∃! v : Cell → ℝ, (∀ p, ¬ path.IsInterior p → v p = u p) ∧ path.InteriorRows v := by
  refine ⟨path.liftInterior u, ⟨fun _ => path.lift_retained u, path.lift_balances_interior u⟩,
    fun v ⟨kept, rows⟩ => ?_⟩
  have start := kept path.start path.start_retained
  have finish := kept path.finish path.finish_retained
  funext p
  by_cases h : path.IsInterior p
  · obtain ⟨i, rfl⟩ := h
    rw [path.lift_linear, path.values_eq_linear rows, start, current, current, start, finish]
  · rw [kept p h, path.lift_retained u h]

private theorem remainder_lift_eq (path : Corridor graph n) (u : Cell → ℝ) (p : Cell)
    (omitted : Face) (pKept : ¬ path.IsInterior p)
    (untouched : ∀ face q, face ≠ omitted → graph.neighbor p face = some q → ¬ path.IsInterior q) :
    terminalRemainder graph (path.liftInterior u) p omitted = terminalRemainder graph u p omitted := by
  have faces (face : Face) :
      (if face = omitted then 0 else graph.difference (path.liftInterior u) p face) =
      (if face = omitted then 0 else graph.difference u p face) := by
    by_cases h : face = omitted
    · simp [h]
    rw [if_neg h, if_neg h, Graph.difference, Graph.difference]
    cases adjacent : graph.neighbor p face
    · rfl
    · rename_i q
      change path.liftInterior u p - path.liftInterior u q = u p - u q
      rw [path.lift_retained u pKept, path.lift_retained u (untouched face q h adjacent)]
  have ground : graph.ground (path.liftInterior u) p = graph.ground u p := by
    simp [Graph.ground, path.lift_retained u pKept]
  rw [terminalRemainder, terminalRemainder, ground, funext faces]

/-- In the reconstructed field, each reduced term is added to the unchanged exterior
face and grounding terms. The incidence premises specify that those faces reach retained
cells. The terminal source terms keep their original values. -/
theorem lifted_terminal_rows (path : Corridor graph n) (u : Cell → ℝ)
    (startUntouched : ∀ face q, face ≠ path.forward 0 →
      graph.neighbor path.start face = some q → ¬ path.IsInterior q)
    (finishUntouched : ∀ face q, face ≠ path.back (Fin.last n) →
      graph.neighbor path.finish face = some q → ¬ path.IsInterior q) :
    graph.row (path.liftInterior u) path.start =
      terminalRemainder graph u path.start (path.forward 0) + path.current u ∧
    graph.row (path.liftInterior u) path.finish =
      terminalRemainder graph u path.finish (path.back (Fin.last n)) - path.current u := by
  have rows := path.terminal_rows (path.lift_balances_interior u)
  rw [path.lift_current u,
    path.remainder_lift_eq u _ _ path.start_retained startUntouched,
    path.remainder_lift_eq u _ _ path.finish_retained finishUntouched] at rows
  exact rows

end Navier.TwoScaleCrossings.Corridor
