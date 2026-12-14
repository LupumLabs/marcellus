import Max.Heat.SteadyDyadicReplay
import Max.Heat.CandidateHeatSeries
import Max.Arithmetic.CompactBinary64
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Exact steady controls on fixed dyadic grids

A grounded 9 S face distinguishes modulus three from modulus nine. A family of square
arrays of unit-resistance paths has terminal conductance 1 S, with a sharp, size-dependent
replay heat excess on each dyadic grid.
-/

namespace Max.SteadyDyadicReplay.Controls

open CurrentCertificate
open IntegralWindingObstructions (checkModularRow)
open Aeneas.Std
open scoped BigOperators

set_option autoImplicit false

/-- One free potential at the tail of a 9 S face, with the head held at zero. -/
def grounded (injection : ℚ) : Circuit 1 1 1 where
  tail := fun _ => .cell 0
  head := fun _ => .electrode 0
  conductance := fun _ => 9
  conductance_pos := fun _ => by decide
  electrodePotential := fun _ => 0
  motionalVoltage := fun _ => 0
  portInflow := fun _ => injection

def groundedRows (scale : ℕ) (injection : ℤ) : ClearedRows 1 where
  factor := fun _ => scale
  matrix := fun _ _ => 9 * scale
  rhs := fun _ => injection

theorem grounded_rational_steady : (grounded 3).Steady (fun _ => 1 / 3) ∧
    (grounded 3).replay (fun _ => 1 / 3) 0 = 3 ∧
    (grounded 3).IsSteadyHeat 1 := by
  have steady : (grounded 3).Steady (fun _ => 1 / 3) :=
    ((grounded 3).checkFeasible_iff _).mp (by decide +kernel)
  exact ⟨steady, by decide +kernel, _, steady, by decide +kernel⟩

theorem grounded_steady_iff (p : Fin 1 → ℚ) : (grounded 3).Steady p ↔ p 0 = 1 / 3 := by
  constructor
  · intro steady
    have current := congrFun ((grounded 3).steadyReplay_eq steady grounded_rational_steady.1) 0
    have replay : (grounded 3).replay p 0 = 9 * p 0 := by
      rw [CandidateHeat.replay_eq_nodes]
      simp [grounded, CandidateHeat.nodeVoltage]
    rw [grounded_rational_steady.2.1, replay] at current
    linarith
  · intro potential
    have same : p = fun _ => 1 / 3 := by
      funext v
      rw [Fin.eq_zero v]
      exact potential
    rw [same]
    exact grounded_rational_steady.1

/-- Every modular row misses at three, since three annihilates the target as well. -/
theorem grounded_mod_three_misses (row : Fin 1 → ZMod 3) :
    (groundedRows 1 3).checkObstruction (grounded 3) 3 row = false := by
  simp [ClearedRows.checkObstruction, checkModularRow, groundedRows, dotProduct]

theorem grounded_mod_nine_rejects :
    (groundedRows 1 3).checkObstruction (grounded 3) 9 (fun _ => 1) = true := by
  decide +kernel

theorem grounded_no_dyadic (precision : ℕ) (numerator : Fin 1 → ℤ) :
    ¬ (grounded 3).Steady (dyadicPotential precision numerator) :=
  (groundedRows 1 3).checkObstruction_sound (grounded 3) grounded_mod_nine_rejects
    precision numerator

/-- The exact value of each finite word has a signed numerator in units of `2^-1074`. -/
theorem grounded_no_binary64 (word : Fin 1 → U64) :
    ¬ (grounded 3).Steady (fun v => (Max.CompactBinary64.valueUnits (word v) : ℚ) / 2 ^ 1074) :=
  grounded_no_dyadic 1074 fun v => Max.CompactBinary64.valueUnits (word v)

/-- A 9/2 A injection accepts the half-volt witness after clearing the row by two. -/
theorem grounded_half_volt_accepts :
    (groundedRows 2 9).checkWitness (grounded (9 / 2)) 1 (fun _ => 1) = true ∧
    (grounded (9 / 2)).Steady (dyadicPotential 1 (fun _ => 1)) ∧
    (grounded (9 / 2)).replay (dyadicPotential 1 (fun _ => 1)) 0 = 9 / 2 ∧
    (grounded (9 / 2)).IsSteadyHeat (9 / 4) := by
  have checked : (groundedRows 2 9).checkWitness (grounded (9 / 2)) 1 (fun _ => 1) = true := by
    decide +kernel
  have steady := ((groundedRows 2 9).checkWitness_iff (grounded (9 / 2)) 1 _).mp checked |>.2
  exact ⟨checked, steady, by decide +kernel, _, steady, by decide +kernel⟩

set_option exponentiation.threshold 2048 in
/-- The half-volt witness is also representable by a finite binary64 encoding. -/
theorem grounded_half_volt_binary64 :
    let word := 0x3fe0000000000000#u64
    Max.CompactBinary64.FiniteWord word ∧ (grounded (9 / 2)).Steady
      (fun _ => (Max.CompactBinary64.valueUnits word : ℚ) / (2 : ℚ) ^ 1074) := by
  have half : (Max.CompactBinary64.valueUnits (0x3fe0000000000000#u64) : ℚ) /
      (2 : ℚ) ^ 1074 = 1 / 2 := by decide +kernel
  have decoded : (fun _ : Fin 1 => (Max.CompactBinary64.valueUnits (0x3fe0000000000000#u64) : ℚ) /
      (2 : ℚ) ^ 1074) = dyadicPotential 1 (fun _ => 1) := by
    funext _
    simpa [dyadicPotential] using half
  refine ⟨by unfold Max.CompactBinary64.FiniteWord; decide +kernel, ?_⟩
  rw [decoded]
  exact grounded_half_volt_accepts.2.1

/-- The accepted integer witness cannot be transferred to a circuit with a different injection. -/
theorem grounded_altered_target_rejected :
    (groundedRows 2 9).checkWitness (grounded 3) 1 (fun _ => 1) = false := by
  decide +kernel

namespace ParallelPaths

variable {n : ℕ}

/-- There are `n + 1` paths, each with `n + 1` edges and `n` internal cells. -/
abbrev Lane (n : ℕ) := Fin (n + 1)
abbrev Edge (n : ℕ) := Fin (n + 1)
abbrev Cell (n : ℕ) := Fin ((n + 1) * n)
abbrev Face (n : ℕ) := Fin ((n + 1) * (n + 1))

def cellIndex (lane : Lane n) (i : Fin n) : Cell n := finProdFinEquiv (lane, i)

def faceIndex (lane : Lane n) (i : Edge n) : Face n := finProdFinEquiv (lane, i)

/-- The edges point from the source electrode at `V` to the ground electrode at zero. -/
def circuit (n : ℕ) (V : ℚ) : Circuit ((n + 1) * n) 2 ((n + 1) * (n + 1)) where
  tail e :=
    let (lane, i) := finProdFinEquiv.symm e
    Fin.cases (.electrode 0) (fun j => .cell (cellIndex lane j)) i
  head e :=
    let (lane, i) := finProdFinEquiv.symm e
    Fin.lastCases (.electrode 1) (fun j => .cell (cellIndex lane j)) i
  conductance := fun _ => 1
  conductance_pos := fun _ => by decide
  electrodePotential := fun k => if k = 0 then V else 0
  motionalVoltage := fun _ => 0
  portInflow := fun _ => 0

/-- Potential on a path in order from source to ground, including both fixed endpoints. -/
def voltage {R : Type*} (source sink : R) (p : Cell n → R) (lane : Lane n) :
    Fin (n + 2) → R :=
  Fin.cons source (Fin.snoc (fun j => p (cellIndex lane j)) sink)

private theorem voltage_head {R : Type*} (source sink : R) (p : Cell n → R) (lane : Lane n) :
    voltage source sink p lane 0 = source := by simp [voltage]

private theorem voltage_inner {R : Type*} (source sink : R) (p : Cell n → R) (lane : Lane n)
    (j : Fin n) : voltage source sink p lane j.castSucc.succ = p (cellIndex lane j) := by
  simp [voltage]

private theorem voltage_last {R : Type*} (source sink : R) (p : Cell n → R) (lane : Lane n) :
    voltage source sink p lane (Fin.last (n + 1)) = sink := by
  rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl]
  simp [voltage]

private theorem tail_face (V : ℚ) (lane : Lane n) (i : Edge n) :
    (circuit n V).tail (faceIndex lane i) =
      Fin.cases (.electrode 0) (fun j => .cell (cellIndex lane j)) i := by
  change (let (a, b) := finProdFinEquiv.symm (finProdFinEquiv (lane, i));
    Fin.cases (motive := fun _ => Node ((n + 1) * n) 2)
      (.electrode 0) (fun j => .cell (cellIndex a j)) b) = _
  rw [Equiv.symm_apply_apply]

private theorem head_face (V : ℚ) (lane : Lane n) (i : Edge n) :
    (circuit n V).head (faceIndex lane i) =
      Fin.lastCases (.electrode 1) (fun j => .cell (cellIndex lane j)) i := by
  change (let (a, b) := finProdFinEquiv.symm (finProdFinEquiv (lane, i));
    Fin.lastCases (motive := fun _ => Node ((n + 1) * n) 2)
      (.electrode 1) (fun j => .cell (cellIndex a j)) b) = _
  rw [Equiv.symm_apply_apply]

private theorem tail_nodes (V : ℚ) (p : Cell n → ℚ) (lane : Lane n) (i : Edge n) :
    CandidateHeat.nodeVoltage p (circuit n V).electrodePotential
      ((circuit n V).tail (faceIndex lane i)) = voltage V 0 p lane i.castSucc := by
  rw [tail_face]
  induction i using Fin.cases with
  | zero => simp [circuit, CandidateHeat.nodeVoltage, voltage]
  | succ j =>
    simp [CandidateHeat.nodeVoltage, Fin.castSucc_succ, voltage_inner]

private theorem head_nodes (V : ℚ) (p : Cell n → ℚ) (lane : Lane n) (i : Edge n) :
    CandidateHeat.nodeVoltage p (circuit n V).electrodePotential
      ((circuit n V).head (faceIndex lane i)) = voltage V 0 p lane i.succ := by
  rw [head_face]
  induction i using Fin.lastCases with
  | last => simp [circuit, CandidateHeat.nodeVoltage, voltage]
  | cast j => simp [CandidateHeat.nodeVoltage, voltage_inner]

theorem replay_drop (V : ℚ) (p : Cell n → ℚ) (lane : Lane n) (i : Edge n) :
    (circuit n V).replay p (faceIndex lane i) =
      voltage V 0 p lane i.castSucc - voltage V 0 p lane i.succ := by
  rw [CandidateHeat.replay_eq_nodes, tail_nodes, head_nodes]
  simp [circuit]

private theorem tail_eq (V : ℚ) (lane : Lane n) (j : Fin n) (e : Face n) :
    (circuit n V).tail e = .cell (cellIndex lane j) ↔ e = faceIndex lane j.succ := by
  obtain ⟨⟨other, i⟩, rfl⟩ := finProdFinEquiv.surjective e
  change (circuit n V).tail (faceIndex other i) = .cell (cellIndex lane j) ↔
    faceIndex other i = faceIndex lane j.succ
  rw [tail_face]
  induction i using Fin.cases with
  | zero => simp [faceIndex, Fin.succ_ne_zero, Ne.symm]
  | succ k => simp [faceIndex, cellIndex, Prod.mk.injEq]

private theorem head_eq (V : ℚ) (lane : Lane n) (j : Fin n) (e : Face n) :
    (circuit n V).head e = .cell (cellIndex lane j) ↔ e = faceIndex lane j.castSucc := by
  obtain ⟨⟨other, i⟩, rfl⟩ := finProdFinEquiv.surjective e
  change (circuit n V).head (faceIndex other i) = .cell (cellIndex lane j) ↔
    faceIndex other i = faceIndex lane j.castSucc
  rw [head_face]
  induction i using Fin.lastCases with
  | last => simp [faceIndex, Fin.castSucc_ne_last, Ne.symm]
  | cast k => simp [faceIndex, cellIndex, Prod.mk.injEq]

/-- The original outflow at each free cell is the difference of two consecutive edge currents. -/
theorem outflow_eq (V : ℚ) (i : Face n → ℚ) (lane : Lane n) (j : Fin n) :
    (circuit n V).outflow i (cellIndex lane j) =
      i (faceIndex lane j.succ) - i (faceIndex lane j.castSucc) := by
  simp only [Circuit.outflow, finiteSum, List.sum_ofFn, CandidateHeat.incidence_eq, tail_eq, head_eq,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

private theorem sum_drops {R : Type*} [AddCommGroup R] (p : Fin (n + 2) → R) :
    ∑ i : Edge n, (p i.castSucc - p i.succ) = p 0 - p (Fin.last (n + 1)) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
  exact (Fin.sum_univ_castSucc p).symm.trans (Fin.sum_univ_succ p)

theorem replay_sum (V : ℚ) (p : Cell n → ℚ) (lane : Lane n) :
    ∑ j : Edge n, (circuit n V).replay p (faceIndex lane j) = V := by
  simp only [replay_drop, sum_drops, voltage_head, voltage_last, sub_zero]

/-- Full steady continuity is equivalent to having the same current on every edge of every path. -/
theorem steady_iff_uniform (V : ℚ) (p : Cell n → ℚ) :
    (circuit n V).Steady p ↔
      ∀ lane : Lane n, ∀ j : Edge n, (circuit n V).replay p (faceIndex lane j) =
        V / (n + 1 : ℕ) := by
  constructor
  · intro steady lane
    have neighbor (j : Fin n) : (circuit n V).replay p (faceIndex lane j.succ) =
        (circuit n V).replay p (faceIndex lane j.castSucc) := by
      have original := steady (cellIndex lane j)
      rw [outflow_eq] at original
      exact sub_eq_zero.mp original
    have same (j : Edge n) : (circuit n V).replay p (faceIndex lane j) =
        (circuit n V).replay p (faceIndex lane 0) := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact (neighbor j).trans ih
    intro j
    rw [same]
    have span := replay_sum V p lane
    simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at span
    have nonzero : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact (eq_div_iff nonzero).2 (by simpa only [mul_comm] using span)
  · intro uniform v
    obtain ⟨⟨lane, j⟩, rfl⟩ := finProdFinEquiv.surjective v
    change (circuit n V).outflow ((circuit n V).replay p) (cellIndex lane j) = 0
    rw [outflow_eq, uniform, uniform, sub_self]

/-- Total outward current at the source electrode. -/
def terminalCurrent (V : ℚ) (p : Cell n → ℚ) : ℚ :=
  ∑ lane : Lane n, (circuit n V).replay p (faceIndex lane 0)

private theorem sum_faces {R : Type*} [AddCommMonoid R] (f : Face n → R) :
    ∑ e, f e = ∑ lane : Lane n, ∑ j : Edge n, f (faceIndex lane j) := by
  calc
    _ = ∑ x : Lane n × Edge n, f (finProdFinEquiv x) := (finProdFinEquiv.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

theorem heat_eq (V : ℚ) (p : Cell n → ℚ) :
    (circuit n V).heat ((circuit n V).replay p) =
      ∑ lane : Lane n, ∑ j : Edge n, ((circuit n V).replay p (faceIndex lane j)) ^ 2 := by
  rw [Circuit.heat, finiteSum, List.sum_ofFn, sum_faces]
  simp [Circuit.faceHeat, circuit]

/-- Every member has the complete terminal law `I = V` and steady heat `V²`. -/
theorem terminal_law (V : ℚ) {p : Cell n → ℚ} (steady : (circuit n V).Steady p) :
    terminalCurrent V p = V ∧ (circuit n V).heat ((circuit n V).replay p) = V ^ 2 := by
  have uniform := (steady_iff_uniform V p).mp steady
  have nonzero : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  constructor
  · simp only [terminalCurrent, uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ _ nonzero]
  · rw [heat_eq]
    simp only [uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem steady_exists (n : ℕ) (V : ℚ) : ∃ p, (circuit n V).Steady p :=
  (circuit n V).zeroPort_steady_exists (fun _ => rfl)

def gridQuotient (n precision : ℕ) : ℤ := ((2 ^ precision / (n + 1) : ℕ) : ℤ)

def gridRemainder (n precision : ℕ) : ℕ := 2 ^ precision % (n + 1)

/-- The least possible heat in excess of the steady 1 W, at terminal voltage one. -/
def gridHeatExcess (n precision : ℕ) : ℚ :=
  let r := gridRemainder n precision
  (r : ℚ) * (((n + 1 : ℕ) : ℚ) - r) / (4 : ℚ) ^ precision

private theorem grid_division (n precision : ℕ) : (2 : ℤ) ^ precision =
    ((n + 1 : ℕ) : ℤ) * gridQuotient n precision + gridRemainder n precision := by
  unfold gridQuotient gridRemainder
  exact_mod_cast (Nat.div_add_mod (2 ^ precision) (n + 1)).symm

/-- The signed difference of two consecutive potential grid numerators. -/
def dropTicks (precision : ℕ) (numerator : Cell n → ℤ) (lane : Lane n) (j : Edge n) : ℤ :=
  let p := voltage ((2 : ℤ) ^ precision) 0 numerator lane
  p j.castSucc - p j.succ

theorem dropTicks_sum (precision : ℕ) (numerator : Cell n → ℤ) (lane : Lane n) :
    ∑ j, dropTicks precision numerator lane j = (2 : ℤ) ^ precision := by
  simp only [dropTicks, sum_drops, voltage_head, voltage_last, sub_zero]

private theorem voltage_dyadic (precision : ℕ) (numerator : Cell n → ℤ) (lane : Lane n)
    (j : Fin (n + 2)) :
    voltage 1 0 (dyadicPotential precision numerator) lane j =
      (↑(voltage ((2 : ℤ) ^ precision) 0 numerator lane j) : ℚ) / (2 : ℚ) ^ precision := by
  induction j using Fin.cases with
  | zero => simp [voltage_head, show (2 : ℚ) ^ precision ≠ 0 by positivity]
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      change voltage 1 0 (dyadicPotential precision numerator) lane (Fin.last (n + 1)) =
        (↑(voltage ((2 : ℤ) ^ precision) 0 numerator lane (Fin.last (n + 1))) : ℚ) /
          (2 : ℚ) ^ precision
      simp [voltage_last]
    | cast j => simp [voltage_inner, dyadicPotential]

theorem replay_ticks (precision : ℕ) (numerator : Cell n → ℤ) (lane : Lane n) (j : Edge n) :
    (circuit n 1).replay (dyadicPotential precision numerator) (faceIndex lane j) =
      (dropTicks precision numerator lane j : ℚ) / (2 : ℚ) ^ precision := by
  rw [replay_drop, voltage_dyadic, voltage_dyadic, dropTicks, Int.cast_sub, sub_div]

private theorem heat_ticks (precision : ℕ) (numerator : Cell n → ℤ) :
    (circuit n 1).heat ((circuit n 1).replay (dyadicPotential precision numerator)) =
      (↑(∑ lane : Lane n, ∑ j, (dropTicks precision numerator lane j) ^ 2) : ℚ) /
        (4 : ℚ) ^ precision := by
  have square : ((2 : ℚ) ^ precision) ^ 2 = (4 : ℚ) ^ precision := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp only [heat_eq, replay_ticks, div_pow, square, Int.cast_sum, Int.cast_pow, Finset.sum_div]

private theorem gridEnergy_ticks (precision : ℕ) (numerator : Cell n → ℤ) :
    let q := gridQuotient n precision
    let r := gridRemainder n precision
    let m : ℤ := (n + 1 : ℕ)
    let minimum := (4 : ℤ) ^ precision + (r : ℤ) * (m - r)
    let energy := ∑ lane : Lane n, ∑ j, (dropTicks precision numerator lane j) ^ 2
    minimum ≤ energy ∧ (energy = minimum ↔ ∀ lane j,
      dropTicks precision numerator lane j = q ∨ dropTicks precision numerator lane j = q + 1) := by
  dsimp only
  let q := gridQuotient n precision
  let r : ℤ := gridRemainder n precision
  let m : ℤ := (n + 1 : ℕ)
  let lower := m * q ^ 2 + r * (2 * q + 1)
  have total (lane : Lane n) : ∑ j, dropTicks precision numerator lane j = m * q + r :=
    (dropTicks_sum precision numerator lane).trans (grid_division n precision)
  have lowerSum : (4 : ℤ) ^ precision + r * (m - r) = ∑ _ : Lane n, lower := by
    have square : (4 : ℤ) ^ precision = ((2 : ℤ) ^ precision) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm precision, pow_mul]
      norm_num
    have divide : (2 : ℤ) ^ precision = m * q + r := grid_division n precision
    rw [square, divide]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (m * q + r) ^ 2 + r * (m - r) = m * (m * q ^ 2 + r * (2 * q + 1))
    ring
  change (4 : ℤ) ^ precision + r * (m - r) ≤ _ ∧ (_ = (4 : ℤ) ^ precision + r * (m - r) ↔ _)
  rw [lowerSum]
  have each (lane : Lane n) : lower ≤ ∑ j, (dropTicks precision numerator lane j) ^ 2 :=
    tickEnergy_least _ q r (total lane)
  refine ⟨Finset.sum_le_sum fun lane _ => each lane, ?_⟩
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le (fun lane _ => each lane)]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun lane => eq_comm.trans (tickEnergy_eq_iff _ q r (total lane))

private theorem grid_minimum_scaled (n precision : ℕ) :
    1 + gridHeatExcess n precision =
      (↑((4 : ℤ) ^ precision + (gridRemainder n precision : ℤ) *
        (((n + 1 : ℕ) : ℤ) - gridRemainder n precision)) : ℚ) / (4 : ℚ) ^ precision := by
  have nonzero : (4 : ℚ) ^ precision ≠ 0 := by positivity
  unfold gridHeatExcess
  push_cast
  rw [add_div, div_self nonzero]

theorem gridHeat_lower (precision : ℕ) (numerator : Cell n → ℤ) :
    1 + gridHeatExcess n precision ≤
      (circuit n 1).heat ((circuit n 1).replay (dyadicPotential precision numerator)) := by
  rw [heat_ticks, grid_minimum_scaled, div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast (gridEnergy_ticks precision numerator).1

theorem gridHeat_eq_iff (precision : ℕ) (numerator : Cell n → ℤ) :
    (circuit n 1).heat ((circuit n 1).replay (dyadicPotential precision numerator)) =
      1 + gridHeatExcess n precision ↔ ∀ lane j,
      dropTicks precision numerator lane j = gridQuotient n precision ∨
      dropTicks precision numerator lane j = gridQuotient n precision + 1 := by
  rw [heat_ticks, grid_minimum_scaled, div_left_inj' (by positivity), Int.cast_inj]
  exact (gridEnergy_ticks precision numerator).2

private def balancedVoltage (n precision j : ℕ) : ℤ :=
  (2 : ℤ) ^ precision - (j : ℤ) * gridQuotient n precision - min j (gridRemainder n precision)

/-- Put all larger drops first on each path, then all smaller drops. -/
def balancedNumerator (n precision : ℕ) (v : Cell n) : ℤ :=
  balancedVoltage n precision ((finProdFinEquiv.symm v).2.val + 1)

private theorem balanced_voltage (precision : ℕ) (lane : Lane n) (j : Fin (n + 2)) :
    voltage ((2 : ℤ) ^ precision) 0 (balancedNumerator n precision) lane j =
      balancedVoltage n precision j.val := by
  induction j using Fin.cases with
  | zero => simp [voltage_head, balancedVoltage]
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      change voltage ((2 : ℤ) ^ precision) 0 (balancedNumerator n precision) lane
        (Fin.last (n + 1)) = balancedVoltage n precision (n + 1)
      have hr : gridRemainder n precision ≤ n + 1 :=
        (Nat.mod_lt _ (Nat.succ_pos n)).le
      rw [voltage_last, balancedVoltage, min_eq_right hr, grid_division n precision]
      ring
    | cast j =>
      rw [voltage_inner, balancedNumerator, cellIndex, Equiv.symm_apply_apply]
      rfl

theorem gridHeat_attained (n precision : ℕ) :
    (circuit n 1).heat ((circuit n 1).replay (dyadicPotential precision (balancedNumerator n precision))) =
      1 + gridHeatExcess n precision := by
  apply (gridHeat_eq_iff precision _).mpr
  intro lane j
  simp only [dropTicks, balanced_voltage, balancedVoltage, Fin.val_succ, Fin.val_castSucc]
  by_cases before : j.val < gridRemainder n precision
  · rw [min_eq_left before.le, min_eq_left (by omega : j.val + 1 ≤ gridRemainder n precision)]
    right
    push_cast
    ring
  · rw [min_eq_right (by omega : gridRemainder n precision ≤ j.val),
      min_eq_right (by omega : gridRemainder n precision ≤ j.val + 1)]
    left
    push_cast
    ring

/-- Three paths retain a positive sharp excess at each finite precision. -/
theorem three_paths_excess (precision : ℕ) : gridHeatExcess 2 precision = 2 / (4 : ℚ) ^ precision := by
  have residue : 2 ^ precision % 3 = 1 ∨ 2 ^ precision % 3 = 2 := by
    induction precision with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  rcases residue with h | h <;> simp [gridHeatExcess, gridRemainder, h] <;> norm_num

theorem three_paths_no_dyadic (precision : ℕ) (numerator : Cell 2 → ℤ) :
    ¬ (circuit 2 1).Steady (dyadicPotential precision numerator) := by
  intro steady
  have lower := gridHeat_lower precision numerator
  rw [(terminal_law 1 steady).2, one_pow, three_paths_excess] at lower
  have positive : 0 < 2 / (4 : ℚ) ^ precision := by positivity
  linarith

/-- Four paths have an exact quarter-volt grid replay at precision two. -/
theorem four_paths_zero_excess : gridHeatExcess 3 2 = 0 := by decide +kernel

theorem four_paths_steady_witness :
    (circuit 3 1).Steady (dyadicPotential 2 (balancedNumerator 3 2)) :=
  ((circuit 3 1).checkFeasible_iff _).mp (by decide +kernel)

end ParallelPaths

end Max.SteadyDyadicReplay.Controls
