import Navier.Endpoint.JointGuard.BenchmarkReplay.Compute
import Navier.Endpoint.JointGuard.BenchmarkReplay.Soundness
import Mathlib.Tactic.Eval

/-! Kernel replay in blocks of eight windows. A checkpoint records all cell columns,
the mesh side and the common scale. The interpreter proposes integer literals and
the kernel checks their length and equality to the state reached by the preceding block. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay

set_option autoImplicit false

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private abbrev Raw := Bool × Nat × List (Int × Int × Int)

/-- Store the positive multiplier as its predecessor for reconstruction by `Nat.succ`. -/
private def record {N : ℕ} (s : ReplayState N) : Raw :=
  (s.shifted, s.scaleMultiplier - 1, s.values.map fun v => (v.constant, v.a, v.b))

private def restore {N : ℕ} (r : Raw) (count : r.2.2.length = N) : ReplayState N :=
  ⟨r.1, r.2.1 + 1, Nat.succ_pos _, r.2.2.map (fun v => ⟨v.1, v.2.1, v.2.2⟩),
    by simpa only [List.length_map] using count⟩

private def nextState {N : ℕ} (grid : RegisteredGrid N) (s : ReplayState N) : ReplayState N :=
  transfer grid s (advance grid s).2

private def march {N : ℕ} (grid : RegisteredGrid N) : ℕ → ReplayState N → ReplayState N
  | 0, s => s
  | k+1, s => march grid k (nextState grid s)

private theorem run_step {N : ℕ} (grid : RegisteredGrid N) (k : ℕ) (s : ReplayState N) :
    run grid (k+1) s = (advance grid s).1 :: run grid k (nextState grid s) := by
  cases k <;> rfl

private theorem run_append {N : ℕ} (grid : RegisteredGrid N) (k n : ℕ) (s : ReplayState N) :
    run grid (k+n) s = run grid k s ++ run grid n (march grid k s) := by
  induction k generalizing s with
  | zero => simp [run, march]
  | succ k ih =>
      rw [Nat.succ_add, run_step, run_step, List.cons_append]
      exact congrArg (List.cons _) (ih (nextState grid s))

/-- The window list and state transition meet at the same checked checkpoint. -/
private theorem checked_chunk {N : ℕ} (grid : RegisteredGrid N) (k n : ℕ)
    (s s' : ReplayState N) (p : GapWindow → Bool)
    (here : (run grid k s).all p = true) (same : march grid k s = s')
    (tail : (run grid n s').all p = true) : (run grid (k+n) s).all p = true := by
  rw [run_append, List.all_append, same, here, tail, Bool.true_and]


/- Emit one named integer state per block boundary. The generated proof checks every
window in the block and the full transition to the next proposed checkpoint. -/
open Lean in
local macro "certify_windows " theoremName:ident order:num " in_blocks_of " width:num
    " with_bound " lo:num " / " hi:num : command => do
  let n := order.getNat
  let k := width.getNat
  if n = 0 || k = 0 then Macro.throwError "positive order and block width required"
  let nameAt (suffix : String) := mkIdent (theoremName.getId.appendAfter suffix)
  let grid := nameAt "Grid"
  let stateAt (t : Nat) := nameAt s!"State{t}"
  let mut decls := #[← `(command| private def $grid := register $order (by decide)),
                     ← `(command| private def $(stateAt 0) := initial $grid)]
  let mut steps : Array (TSyntax `tactic) := #[]
  for block in [:((n - 1) / k)] do
    let start := block * k
    let stop := start + k
    let prior := stateAt start
    let next := stateAt stop
    let remaining := quote (n - stop)
    decls := decls.push (← `(command| private def $next : ReplayState $order :=
      restore (eval% record (march $grid $width $prior)) (by decide +kernel)))
    steps := steps.push (← `(tactic| refine checked_chunk $grid $width $remaining $prior $next _
      (by decide +kernel) (by decide +kernel) ?_))
  steps := steps.push (← `(tactic| decide +kernel))
  decls := decls.push (← `(command| theorem $theoremName :
    (windows $order (by decide)).all (checkWindow $order $lo $hi) = true := by $steps:tactic*))
  return ⟨mkNullNode (decls.map TSyntax.raw)⟩

certify_windows checked80 80 in_blocks_of 8 with_bound 808967999 / 81920000000
certify_windows checked160 160 in_blocks_of 8 with_bound 12943391999 / 1310720000000

private def firstWindow (N : ℕ) (positive : 0 < N) : GapWindow :=
  let grid := register N positive
  (advance grid (initial grid)).1

private theorem firstWindow_mem (N : ℕ) (positive : 0 < N) : firstWindow N positive ∈ windows N positive := by
  cases N with
  | zero => exact (Nat.lt_irrefl _ positive).elim
  | succ n => exact List.mem_cons_self

private theorem attainedAtStart (N : ℕ) (positive : 0 < N) (num den : ℕ) (denPositive : 0 < den)
    (words : let w := firstWindow N positive
      (100 * w.start.constant + w.start.b) * (den : ℤ) = 100 * (w.scale : ℤ) * (num : ℤ)) :
    ∃ w ∈ windows N positive, w.value 0 (1 / 100) 0 = (num : ℝ) / den := by
  let w := firstWindow N positive
  refine ⟨w, firstWindow_mem N positive, ?_⟩
  have exactWords : (100 * (w.start.constant : ℝ) + w.start.b) * (den : ℝ) =
      100 * w.scale * num := by exact_mod_cast words
  have scale_ne : (w.scale : ℝ) ≠ 0 := by exact_mod_cast w.scale_pos.ne'
  have den_ne : (den : ℝ) ≠ 0 := by exact_mod_cast denPositive.ne'
  unfold GapWindow.value Affine.eval
  field_simp [scale_ne, den_ne]
  nlinarith only [exactWords]

/-- The first numerical window attains the certified lower bound at admissible parameters. -/
theorem attains80 : ∃ w ∈ windows 80 (by decide), w.value 0 (1 / 100) 0 = 808967999 / 81920000000 :=
  attainedAtStart 80 (by decide) 808967999 81920000000 (by decide) (by decide +kernel)

/-- The registered 160-cell replay attains its bound on the same admissible parameter pair. -/
theorem attains160 : ∃ w ∈ windows 160 (by decide), w.value 0 (1 / 100) 0 = 12943391999 / 1310720000000 :=
  attainedAtStart 160 (by decide) 12943391999 1310720000000 (by decide) (by decide +kernel)

end Navier.Endpoint.JointGuard.DirectionalBenchmark.Replay
