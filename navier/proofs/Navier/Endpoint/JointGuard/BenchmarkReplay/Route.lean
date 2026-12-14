import Navier.Endpoint.JointGuard.BenchmarkReplay.Conformance

/-! The real finite-volume route and its exact equality to every emitted integer window. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

def shiftAt : ℕ → Bool
  | 0 => false
  | k + 1 => !(shiftAt k)

noncomputable section

/-- The prescribed finite-volume evolution starts from the cell averages and applies the
conservative overlap remap to the source-evolved state at each change of mesh. -/
def fvmStart (N : ℕ) (positive : 0 < N) (a b : ℝ) : ℕ → Fin N → ℝ
  | 0 => registeredInitial N positive a b
  | k + 1 => (registeredOverlap N positive (shiftAt k)).remap fun i =>
      fvmStart N positive a b k i + registeredSourceIncrement N positive (shiftAt k) i

/-- The signed physical row observes the linear evolution within a single closed window. -/
def fvmGap (N : ℕ) (positive : 0 < N) (a b : ℝ) (k : ℕ) (phase : ℝ) : ℝ :=
  1 / 100 + ∑ i, registeredGapWeight N positive (shiftAt k) i *
    (fvmStart N positive a b k i + phase * registeredSourceIncrement N positive (shiftAt k) i)

private structure Represents (N : ℕ) (positive : 0 < N) (a b : ℝ) (k : ℕ) (s : ReplayState N) : Prop where
  side : s.shifted = shiftAt k
  cells : ∀ i, decodedCell s s.cellValues a b i = fvmStart N positive a b k i

private theorem Represents.next {N : ℕ} {positive : 0 < N} {a b : ℝ} {k : ℕ} {state : ReplayState N}
    (rep : Represents N positive a b k state) :
    let grid := register N positive
    Represents N positive a b (k + 1) (transfer grid state (advance grid state).2) := by
  let grid := register N positive
  let finish := (advance grid state).2
  refine ⟨?_, ?_⟩
  · exact congrArg Bool.not rep.side
  · intro j
    rw [transfer_eq_registered_remap N positive state finish, fvmStart, ← rep.side]
    apply congrArg (fun v => (registeredOverlap N positive state.shifted).remap v j)
    funext i
    rw [show finish = (advance (register N positive) state).2 from rfl,
      decoded_advance N positive state a b, rep.cells]

private theorem run_cons {N : ℕ} (grid : RegisteredGrid N) (k : ℕ) (state : ReplayState N) :
    run grid (k + 1) state =
      (advance grid state).1 :: run grid k (transfer grid state (advance grid state).2) := by
  cases k <;> rfl

private theorem run_window_conforms (N : ℕ) (positive : 0 < N) (a b phase : ℝ)
    (remaining k : ℕ) (state : ReplayState N) (rep : Represents N positive a b k state)
    {j : ℕ} {w : GapWindow} (selected : (run (register N positive) remaining state)[j]? = some w) :
    w.value a b phase = fvmGap N positive a b (k + j) phase := by
  induction remaining generalizing k state j with
  | zero => simp [run] at selected
  | succ remaining ih =>
    rw [run_cons] at selected
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at selected
      subst w
      rw [Nat.add_zero, advance_observes_cells N positive state]
      simp only [rep.cells, rep.side, fvmGap]
    | succ j =>
      rw [List.getElem?_cons_succ] at selected
      rw [show k + (j + 1) = (k + 1) + j by omega]
      exact ih (k + 1) _ rep.next selected

/-- At any phase of any emitted window, the checked affine value is the observation of
the prescribed finite-volume route on the same parameters and the same side of the cut. -/
theorem windows_value_eq_fvm (N : ℕ) (positive : 0 < N) (a b phase : ℝ)
    (j : Fin (windows N positive).length) :
    ((windows N positive).get j).value a b phase = fvmGap N positive a b j.val phase := by
  let state := initial (register N positive)
  have start : Represents N positive a b 0 state :=
    ⟨rfl, decoded_initial N positive a b⟩
  have selected : (windows N positive)[j.val]? = some ((windows N positive).get j) := by
    rw [List.get_eq_getElem]
    exact List.getElem?_eq_getElem j.isLt
  simpa only [Nat.zero_add] using run_window_conforms N positive a b phase N 0 state start selected

/-- At the zero parameter pair, zeroing the first remap disagrees in every target cell.
For `1 < N` this is the actual transition between the first two emitted windows. -/
theorem first_transfer_positive (N : ℕ) (positive : 0 < N) (j : Fin N) :
    let grid := register N positive
    let state := initial grid
    let next := transfer grid state (advance grid state).2
    0 < decodedCell next next.cellValues 0 0 j := by
  let state := initial (register N positive)
  have start : Represents N positive 0 0 0 state :=
    ⟨rfl, decoded_initial N positive 0 0⟩
  refine lt_of_lt_of_eq ?_ (start.next.cells j).symm
  apply Overlap.remap_positive
  intro i
  let c := registeredCell N positive false i
  have source : (c.sourceNumerator : ℝ) = 3 * ((c.left : ℝ) + c.right - 3 * (N : ℝ)) := by
    exact_mod_cast (registeredCell_numerators N positive false i).1
  simp only [fvmStart, registeredInitial, shiftAt, zero_mul, add_zero, registeredSourceIncrement]
  change 0 < 1 + (c.sourceNumerator : ℝ) / (2 * (3 * (N : ℝ)) ^ 2)
  rw [source]
  have nOne : (1 : ℝ) ≤ N := by exact_mod_cast positive
  have denominator : 0 < 2 * (3 * (N : ℝ)) ^ 2 := by
    have h : (0 : ℝ) < N := Nat.cast_pos.mpr positive
    positivity
  have lower : -1 < 3 * ((c.left : ℝ) + c.right - 3 * (N : ℝ)) / (2 * (3 * (N : ℝ)) ^ 2) := by
    apply (lt_div_iff₀ denominator).2
    nlinarith only [nOne, Nat.cast_nonneg (α := ℝ) c.left, Nat.cast_nonneg (α := ℝ) c.right,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr nOne)]
  linarith only [lower]

end
end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
