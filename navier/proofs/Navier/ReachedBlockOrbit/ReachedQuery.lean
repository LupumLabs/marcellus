import Navier.ReachedBlockOrbit.Observation
import Navier.ReachedBlockOrbit.Orbit

/-! A reached query fixes its stages, residuals and signed terminal row.
The caller supplies a partition and an elapsed stop within the actual orbit. -/

namespace Navier.ReachedBlockOrbit.ReachedQuery

open scoped Matrix BigOperators
open Navier.ReachedBlockOrbit.Blocks
open Navier.ReachedBlockOrbit.Orbit (Node spacing)

noncomputable section

variable {N m : ℕ}

/-- The slope multiplier uses the same cell width as the terminal mesh.
The finite cell index identifies the right node of that cell. -/
theorem inverseWidth_mul_observation_gap (shifted : Bool) (cell : Fin N) :
    Orbit.inverseWidth N shifted cell.succ.val *
      (Observation.node N shifted cell.succ - Observation.node N shifted cell.castSucc) =
        spacing N := by
  have width : 0 < N := Nat.zero_lt_of_lt cell.isLt
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast width.ne'
  cases shifted with
  | false =>
    have uniform (i : Node N) : Observation.node N false i = (i.val : ℝ) / (N : ℝ) := by
      simp only [Observation.node, Bool.false_eq_true, if_false, add_zero]
      split_ifs with hzero hlast
      · simp [hzero]
      · simp [hlast, hn]
      · rfl
    rw [uniform, uniform]
    norm_num [Orbit.inverseWidth, ReachedWords.slopeMultiplier, Orbit.spacing, Fin.val_succ,
      Nat.cast_succ]
    ring
  | true =>
    by_cases one : N = 1
    · subst N
      have hzero : cell = 0 := Fin.ext (by have h := cell.isLt; omega)
      subst cell
      norm_num [Orbit.inverseWidth, ReachedWords.slopeMultiplier, Orbit.spacing, Observation.node]
    have wide : 1 < N := by omega
    by_cases first : cell.val = 0
    · have leftEq : cell.castSucc = 0 := Fin.ext first
      have rightInside : cell.succ.val < N := by simpa [first] using wide
      rw [leftEq, Observation.node_zero, Observation.node_interior true (Nat.succ_pos _) rightInside]
      norm_num [Orbit.inverseWidth, ReachedWords.slopeMultiplier, Orbit.spacing, first, wide]
      ring
    have leftInside : 0 < cell.castSucc.val := Nat.pos_of_ne_zero first
    rw [Observation.node_interior true leftInside cell.isLt]
    by_cases last : cell.succ.val = N
    · have rightEq : cell.succ = Fin.last N := Fin.ext last
      have hcast : (cell.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast last
      rw [rightEq, Observation.node_last width]
      norm_num [Orbit.inverseWidth, ReachedWords.slopeMultiplier, Orbit.spacing, wide, one]
      field_simp
      linarith
    have rightInside : cell.succ.val < N := by
      have h := cell.isLt
      simp only [Fin.val_succ] at last ⊢
      omega
    have notFirst : cell.succ.val ≠ 1 := by
      simp only [Fin.val_succ]
      omega
    have interiorMultiplier : ReachedWords.slopeMultiplier N true cell.succ.val = 4 := by
      simp only [ReachedWords.slopeMultiplier, if_neg notFirst, if_neg last, ite_self]
    rw [Observation.node_interior true (Nat.succ_pos _) rightInside, Orbit.inverseWidth,
      interiorMultiplier]
    norm_num [Orbit.spacing, Fin.val_succ, Nat.cast_succ]
    ring

/-- The one-cell shifted mesh has just the two common endpoints. -/
theorem shifted_single_cell_inverseWidth :
    Orbit.inverseWidth 1 true 1 *
      (Observation.node 1 true (Fin.last 1) - Observation.node 1 true 0) = spacing 1 :=
  inverseWidth_mul_observation_gap true (0 : Fin 1)

/-- The benchmark tube is needed only through the admitted phase of the orbit. -/
structure Admitted (N : ℕ) : Prop where
  width : 0 < N
  tube : ∀ j < N, Orbit.WindowTube N j

theorem Admitted.of_histories (width : 0 < N)
    (ideal : ∀ j < N, Orbit.HistoryTube j (Orbit.ideal N j))
    (rounded : ∀ j < N, Orbit.HistoryTube j (Orbit.rounded N j)) : Admitted N :=
  ⟨width, fun j hj => Orbit.WindowTube.of_histories (ideal j hj) (rounded j hj)⟩

namespace Admitted

variable (b : Admitted N)

include b in
theorem spacing_nonneg : 0 ≤ spacing N := (Orbit.spacing_pos b.width).le

def evolve (j : ℕ) (within : j < N) (s : ℝ) (nonneg : 0 ≤ s) (fits : s ≤ spacing N) :
    Evolution (Node N) := Orbit.evolution N j s b.width nonneg fits (b.tube j within)

def full (j : ℕ) (within : j < N) : Evolution (Node N) :=
  b.evolve j within (spacing N) b.spacing_nonneg le_rfl

theorem partial_response (j : ℕ) (within : j < N) (s : ℝ) (nonneg : 0 ≤ s)
    (fits : s ≤ spacing N) :
    (Orbit.partial N j s).response =
      (b.evolve j within s nonneg fits).transport.val *ᵥ (Orbit.outgoing N j).response +
        s • (b.evolve j within s nonneg fits).residual :=
  Orbit.partial_response N j s b.width nonneg fits (b.tube j within)

theorem full_response (j : ℕ) (within : j < N) :
    (Orbit.partial N j (spacing N)).response =
      (b.full j within).transport.val *ᵥ (Orbit.outgoing N j).response +
        spacing N • (b.full j within).residual :=
  b.partial_response j within (spacing N) b.spacing_nonneg le_rfl

def pair (k : ℕ) (within : 2 * k + 1 < N) : Pair (Node N) where
  uniform := b.full (2 * k) (by omega)
  forward := Orbit.remap N false
  shifted := b.full (2 * k + 1) within
  reverse := Orbit.remap N true

include b in
theorem forward_response (k : ℕ) :
    (Orbit.outgoing N (2 * k + 1)).response =
      (Orbit.remap N false).val *ᵥ (Orbit.partial N (2 * k) (spacing N)).response := by
  have parity : (2 * k) % 2 = 0 := by omega
  simpa [parity] using Orbit.remap_response N (2 * k) b.width

include b in
theorem reverse_response (k : ℕ) :
    (Orbit.outgoing N (2 * (k + 1))).response =
      (Orbit.remap N true).val *ᵥ (Orbit.partial N (2 * k + 1) (spacing N)).response := by
  have parity : (2 * k + 1) % 2 = 1 := by omega
  have next : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  simpa [parity, next] using Orbit.remap_response N (2 * k + 1) b.width

theorem run_pair (k : ℕ) (within : 2 * k + 1 < N) :
    run ((b.pair k within).stages (spacing N) b.spacing_nonneg) (Orbit.outgoing N (2 * k)).response =
      (Orbit.outgoing N (2 * (k + 1))).response := by
  simp only [pair, Pair.stages, run, Stage.source, Stage.transport, add_zero]
  rw [← b.full_response (2 * k), ← b.forward_response k, ← b.full_response (2 * k + 1),
    ← b.reverse_response k]

def pairsFrom (first count : ℕ) (within : 2 * (first + count) ≤ N) : List (Pair (Node N)) :=
  match count with
  | 0 => []
  | count + 1 => b.pair first (by omega) :: pairsFrom (first + 1) count (by omega)

theorem pairsFrom_length (first count : ℕ) (within : 2 * (first + count) ≤ N) :
    (b.pairsFrom first count within).length = count := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih => simp only [pairsFrom, List.length_cons, ih]

theorem run_pairsFrom (first count : ℕ) (within : 2 * (first + count) ≤ N) :
    run (pairsStages (b.pairsFrom first count within) (spacing N) b.spacing_nonneg)
      (Orbit.outgoing N (2 * first)).response = (Orbit.outgoing N (2 * (first + count))).response := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    rw [pairsFrom, pairsStages, List.flatMap_cons, run_append, b.run_pair]
    change run (pairsStages (b.pairsFrom (first + 1) count (by omega)) (spacing N) b.spacing_nonneg)
      (Orbit.outgoing N (2 * (first + 1))).response = _
    rw [ih, show first + 1 + count = first + (count + 1) by omega]

def block (first m : ℕ) (within : 2 * (first + m) ≤ N) : Block (Node N) m :=
  ⟨b.pairsFrom first m within, b.pairsFrom_length first m within⟩

def blocksFrom (first m count : ℕ) (within : 2 * (first + m * count) ≤ N) : List (Block (Node N) m) :=
  match count with
  | 0 => []
  | count + 1 => b.block first m (by rw [Nat.mul_succ] at within; omega) ::
      blocksFrom (first + m) m count (by rw [Nat.mul_succ] at within; omega)

theorem blocksFrom_length (first m count : ℕ) (within : 2 * (first + m * count) ≤ N) :
    (b.blocksFrom first m count within).length = count := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih => simp only [blocksFrom, List.length_cons, ih]

theorem run_blocksFrom (first m count : ℕ) (within : 2 * (first + m * count) ≤ N) :
    run (blocksStages (b.blocksFrom first m count within) (spacing N) b.spacing_nonneg)
      (Orbit.outgoing N (2 * first)).response =
        (Orbit.outgoing N (2 * (first + m * count))).response := by
  induction count generalizing first with
  | zero => simp [blocksFrom, blocksStages, run]
  | succ count ih =>
    rw [blocksFrom, blocksStages, List.flatMap_cons, run_append, Block.stages, block, b.run_pairsFrom]
    change run (blocksStages (b.blocksFrom (first + m) m count (by rw [Nat.mul_succ] at within; omega))
      (spacing N) b.spacing_nonneg) (Orbit.outgoing N (2 * (first + m))).response = _
    rw [ih, show first + m + m * count = first + m * (count + 1) by rw [Nat.mul_succ]; omega]

private theorem elapsed_blocks (blocks : List (Block (Node N) m)) :
    elapsed (blocksStages blocks (spacing N) b.spacing_nonneg) =
      2 * (blocks.length : ℝ) * (m : ℝ) * spacing N := by
  induction blocks with
  | nil => simp [blocksStages, elapsed]
  | cons first rest ih =>
    change elapsed (first.stages (spacing N) b.spacing_nonneg ++
      blocksStages rest (spacing N) b.spacing_nonneg) = _
    rw [elapsed_append, Block.stages, elapsed_pairsStages, first.length_eq, ih]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem elapsed_blocksFrom (first m count : ℕ) (within : 2 * (first + m * count) ≤ N) :
    elapsed (blocksStages (b.blocksFrom first m count within) (spacing N) b.spacing_nonneg) =
      2 * (count : ℝ) * (m : ℝ) * spacing N := by
  rw [b.elapsed_blocks, b.blocksFrom_length]

end Admitted

/-- An elapsed stop at a full-window duration is incoming. The explicit
outgoing cases include the preceding remap. -/
inductive Stop (h : ℝ) where
  | outgoingUniform
  | inUniform (s : ℝ) (positive : 0 < s) (fits : s ≤ h)
  | outgoingShifted
  | inShifted (s : ℝ) (positive : 0 < s) (fits : s ≤ h)

def Stop.shifted {h : ℝ} : Stop h → Bool
  | .outgoingUniform | .inUniform .. => false
  | .outgoingShifted | .inShifted .. => true

def Stop.duration {h : ℝ} : Stop h → ℝ
  | .outgoingUniform => 0
  | .inUniform s _ _ => s
  | .outgoingShifted => h
  | .inShifted s _ _ => h + s

theorem Stop.duration_nonneg {h : ℝ} (stop : Stop h) (nonneg : 0 ≤ h) : 0 ≤ stop.duration := by
  cases stop with
  | outgoingUniform => exact le_rfl
  | inUniform _ positive _ => exact positive.le
  | outgoingShifted => exact nonneg
  | inShifted _ positive _ => exact add_nonneg nonneg positive.le

def Stop.state (stop : Stop (spacing N)) (k : ℕ) : Orbit.State N :=
  match stop with
  | .outgoingUniform => Orbit.outgoing N (2 * k)
  | .inUniform s _ _ => Orbit.partial N (2 * k) s
  | .outgoingShifted => Orbit.outgoing N (2 * k + 1)
  | .inShifted s _ _ => Orbit.partial N (2 * k + 1) s

def Stop.fragment (stop : Stop (spacing N)) (b : Admitted N) (k : ℕ) (within : 2 * k + 1 < N) :
    PairFragment (Node N) (spacing N) :=
  match stop with
  | .outgoingUniform => .start
  | .inUniform s positive fits => .uniform (b.evolve (2 * k) (by omega) s positive.le fits)
      s positive.le fits
  | .outgoingShifted => .afterForward (b.full (2 * k) (by omega)) (Orbit.remap N false)
  | .inShifted s positive fits => .shifted (b.full (2 * k) (by omega)) (Orbit.remap N false)
      (b.evolve (2 * k + 1) within s positive.le fits) s positive.le fits

theorem Stop.elapsed_fragment (stop : Stop (spacing N)) (b : Admitted N) (k : ℕ)
    (within : 2 * k + 1 < N) :
    elapsed ((stop.fragment b k within).stages b.spacing_nonneg) = stop.duration := by
  cases stop <;> simp only [fragment, duration, PairFragment.stages, elapsed, Stage.duration,
    add_zero, zero_add]

theorem Stop.run_fragment (stop : Stop (spacing N)) (b : Admitted N) (k : ℕ) (within : 2 * k + 1 < N) :
    run ((stop.fragment b k within).stages b.spacing_nonneg) (Orbit.outgoing N (2 * k)).response =
      (stop.state k).response := by
  cases stop with
  | outgoingUniform => rfl
  | inUniform s positive fits =>
    exact (b.partial_response (2 * k) (by omega) s positive.le fits).symm
  | outgoingShifted =>
    simp only [fragment, PairFragment.stages, run, Stage.transport, Stage.source, add_zero, state]
    rw [← b.full_response (2 * k), ← b.forward_response k]
  | inShifted s positive fits =>
    simp only [fragment, PairFragment.stages, run, Stage.transport, Stage.source, add_zero, state]
    rw [← b.full_response (2 * k), ← b.forward_response k, ← b.partial_response (2 * k + 1)]

/-- The partition determines one trace in the orbit. `unfinishedPairs` is
strictly smaller than the size of a completed block. -/
structure Query (N m : ℕ) where
  startup : ℕ
  completed : ℕ
  unfinishedPairs : Fin m
  stop : Stop (spacing N)

namespace Query

variable (q : Query N m)

def blockEnd : ℕ := q.startup + m * q.completed
def pairIndex : ℕ := q.blockEnd + q.unfinishedPairs.val
def time : ℝ := 2 * (q.pairIndex : ℝ) * spacing N + q.stop.duration
def state : Orbit.State N := q.stop.state q.pairIndex

/-- All stops through the end of the benchmark bracket have both windows
of their current pair within the width's time-one tube. -/
theorem within_of_time_le (width : 4 ≤ N) (inBracket : q.time ≤ 5 / 8) :
    2 * q.pairIndex + 1 < N := by
  have positive : 0 < N := by omega
  have start : 2 * (q.pairIndex : ℝ) * spacing N ≤ 5 / 8 := by
    refine (le_add_of_nonneg_right (q.stop.duration_nonneg (Orbit.spacing_pos positive).le)).trans
      inBracket
  have scaled := mul_le_mul_of_nonneg_right start (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_assoc, Orbit.spacing_mul_width positive, mul_one] at scaled
  have wide : (4 : ℝ) ≤ N := by exact_mod_cast width
  have endOfPair : 2 * (q.pairIndex : ℝ) + 1 < (N : ℝ) := by linarith
  exact_mod_cast endOfPair

/-- Form the block partition for a stop after the startup prefix. -/
def atPair (positive : 0 < m) {startup next : ℕ} (_ : startup ≤ next)
    (stop : Stop (spacing N)) : Query N m where
  startup := startup
  completed := (next - startup) / m
  unfinishedPairs := ⟨(next - startup) % m, Nat.mod_lt _ positive⟩
  stop := stop

theorem pairIndex_atPair (positive : 0 < m) {startup next : ℕ} (afterStartup : startup ≤ next)
    (stop : Stop (spacing N)) : (atPair positive afterStartup stop).pairIndex = next := by
  have split := Nat.mod_add_div (next - startup) m
  unfold atPair pairIndex blockEnd
  dsimp only
  omega

def blocks (b : Admitted N) (within : 2 * q.pairIndex + 1 < N) : Blocks.Query (Node N) (spacing N) m where
  startup := b.pairsFrom 0 q.startup (by unfold pairIndex blockEnd at within; omega)
  completed := b.blocksFrom q.startup m q.completed (by unfold pairIndex blockEnd at within; omega)
  tail :=
    { pairs := b.pairsFrom q.blockEnd q.unfinishedPairs.val (by unfold pairIndex at within; omega)
      length_lt := by rw [b.pairsFrom_length]; exact q.unfinishedPairs.isLt
      fragment := q.stop.fragment b q.pairIndex within }
  ell := Observation.weights N q.stop.shifted
  mass_le := Observation.mass_le b.width q.stop.shifted

theorem elapsed_eq_time (b : Admitted N) (within : 2 * q.pairIndex + 1 < N) :
    elapsed ((q.blocks b within).stages b.spacing_nonneg) = q.time := by
  simp only [Blocks.Query.stages, blocks, Tail.stages, elapsed_append]
  rw [elapsed_pairsStages, b.pairsFrom_length, b.elapsed_blocksFrom, elapsed_pairsStages,
    b.pairsFrom_length, q.stop.elapsed_fragment]
  simp only [time, pairIndex, blockEnd, Nat.cast_add, Nat.cast_mul]
  ring

theorem response_eq (b : Admitted N) (within : 2 * q.pairIndex + 1 < N) :
    (q.blocks b within).response b.spacing_nonneg = q.state.response := by
  simp only [Blocks.Query.response, Blocks.Query.stages, blocks, Tail.stages, state]
  rw [run_append, run_append, run_append]
  have initial : (Orbit.outgoing N (2 * 0)).response = 0 := Orbit.outgoing_zero_response N
  rw [← initial, b.run_pairsFrom]
  simp only [Nat.zero_add]
  rw [b.run_blocksFrom, show q.startup + m * q.completed = q.blockEnd from rfl, b.run_pairsFrom]
  exact q.stop.run_fragment b q.pairIndex within

/-- Reconstruct the physical primitive from the scaled nodal state. -/
def primitive (y : Node N → ℝ) : Node N → ℝ :=
  fun i => Observation.node N q.stop.shifted i + (spacing N ^ 2 / 4) * y i

/-- The actual difference of the two physical observations, divided by
the width. Both use the row from the query's own mesh. -/
def observation : ℝ :=
  (Observation.evaluate N q.stop.shifted (q.primitive q.state.rounded) -
    Observation.evaluate N q.stop.shifted (q.primitive q.state.ideal)) / spacing N

theorem observation_eq (b : Admitted N) (within : 2 * q.pairIndex + 1 < N) :
    q.observation = (q.blocks b within).observation b.spacing_nonneg (1 / 4) := by
  rw [observation, Observation.evaluate_sub]
  have difference : q.primitive q.state.rounded - q.primitive q.state.ideal =
      (-spacing N / 4) • q.state.response := by
    funext i
    simp only [primitive, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Orbit.State.response]
    ring
  rw [difference, dotProduct_smul, Blocks.Query.observation, q.response_eq b within, smul_eq_mul]
  change (-spacing N / 4) * (Observation.weights N q.stop.shifted ⬝ᵥ q.state.response) / spacing N =
    -(1 / 4) * (Observation.weights N q.stop.shifted ⬝ᵥ q.state.response)
  field_simp [(Orbit.spacing_pos b.width).ne']

/-- The finite block bound applies to the observation of this actual orbit. -/
theorem abs_observation_le (b : Admitted N) (within : 2 * q.pairIndex + 1 < N) :
    |q.observation| ≤ (1 / 4) * (q.blocks b within).observedEnvelope b.spacing_nonneg +
      (3 * (1 / 4) / 32) * (q.blocks b within).cutoff b.spacing_nonneg +
      (3 * (1 / 4) / 16) * (m : ℝ) * spacing N := by
  rw [q.observation_eq b within]
  exact (q.blocks b within).abs_observation_le b.spacing_nonneg (by norm_num)

theorem abs_observation_le_centered (b : Admitted N) (within : 2 * q.pairIndex + 1 < N)
    (center : Block (Node N) m → ℝ) :
    |q.observation| ≤ (1 / 4) * (q.blocks b within).observedCenteredEnvelope b.spacing_nonneg center +
      (3 * (1 / 4) / 32) * (q.blocks b within).cutoff b.spacing_nonneg +
      (3 * (1 / 4) / 16) * (m : ℝ) * spacing N := by
  rw [q.observation_eq b within]
  exact (q.blocks b within).abs_observation_le_centered b.spacing_nonneg (by norm_num)
    (Observation.sum_weights b.width q.stop.shifted) center

end Query

/-- The charge of each evolution carries its own elapsed source through
exactly the suffix following it. Remap stages contribute zero. -/
def signedCharge (ell : Node N → ℝ) : List (Stage (Node N)) → ℝ
  | [] => 0
  | stage :: rest => ell ⬝ᵥ ((transport rest).val *ᵥ stage.source) + signedCharge ell rest

theorem run_charge_eq (ell : Node N → ℝ) (stages : List (Stage (Node N))) :
    ell ⬝ᵥ run stages 0 = signedCharge ell stages := by
  induction stages with
  | nil => simp [run, signedCharge]
  | cons stage rest ih =>
    simp only [run, Matrix.mulVec_zero, zero_add, signedCharge]
    rw [run_affine, dotProduct_add, ih]

/-- The independently defined normalized reached observation is exactly
its chronologically transported elapsed signed charge. -/
theorem Query.observation_eq_charge (q : Query N m) (b : Admitted N) (within : 2 * q.pairIndex + 1 < N) :
    q.observation = -(1 / 4) * signedCharge (Observation.weights N q.stop.shifted)
      ((q.blocks b within).stages b.spacing_nonneg) := by
  rw [q.observation_eq b within]
  unfold Blocks.Query.observation Blocks.Query.response
  rw [run_charge_eq]
  rfl

end
end Navier.ReachedBlockOrbit.ReachedQuery
