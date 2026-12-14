import Max.Whitney.WhitneyReturnFanCover
import Mathlib.Data.Matrix.Reflection

/-! # Terminal observations on the square Whitney fans

Two directions are invisible to all returns that travel through the center between
peripheral visits. The two oriented direct bridges separately detect those directions.
Five short words recover a general real center input from signed terminal drifts.
Thus an exact linear state summary for those drifts has dimension at least five,
even if its decoder may be nonlinear and may depend on the word.
-/

namespace Max.TerminalGainCounterexamples

open Matrix
open RemeshingProjectionCycle (wordMap loss loss_nonnegative)
open WhitneyFiniteReturnControls (Coordinates Gram f etaSq etaSq_value)
open WhitneyReturnFanCover (centerRead centerRead_apply physicalReturn replay_on_fields)
open WhitneyReturnFanTransfer (Coord state transfer transferMatrix)
open WhitneyReturnRuns (Peripheral Visit replay)
open scoped InnerProductSpace

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Pull the terminal read back through the listed interior visits, in chronological order.
The final transfer always returns to the center. -/
def endpointRow (start : Visit) : List Visit → Coordinates
  | [] => f ᵥ* transferMatrix .center start
  | next :: rest => endpointRow next rest ᵥ* transferMatrix next start

/-- Subtract the read of the original center input. -/
def driftRow (interior : List Visit) : Coordinates := endpointRow .center interior - f

/-- Signed physical Whitney read at the two endpoints of a return. -/
noncomputable def physicalDrift (interior : List Visit) (x : Coord .center) : ℝ :=
  ⟪WhitneyFanGeometry.read,
    wordMap (physicalReturn interior) (state .center x) - state .center x⟫_ℝ

private def realVec {n : ℕ} (x : Fin n → ℚ) : Fin n → ℝ := fun i => (x i : ℝ)

private theorem pullRow (row : Coordinates) (target source : Visit) (x : Coord source) :
    realVec row ⬝ᵥ (transfer target source x) =
      realVec (row ᵥ* transferMatrix target source) ⬝ᵥ x := by
  change realVec row ⬝ᵥ ((Rat.castHom ℝ).mapMatrix (transferMatrix target source) *ᵥ x) = _
  rw [dotProduct_mulVec]
  congr 1
  exact funext fun j => ((Rat.castHom ℝ).map_vecMul (transferMatrix target source) row j).symm

private theorem endpointRow_correct (start : Visit) (interior : List Visit) (x : Coord start) :
    centerRead (replay transfer.toTransfer start interior x) =
      realVec (endpointRow start interior) ⬝ᵥ x := by
  induction interior generalizing start with
  | nil => exact (centerRead_apply _).trans (pullRow _ _ _ _)
  | cons next rest ih => exact (ih next _).trans (pullRow _ _ _ _)

private theorem physicalDrift_read (interior : List Visit) (x : Coord .center) :
    physicalDrift interior x = centerRead (replay transfer.toTransfer .center interior x) -
      centerRead x := by
  rw [physicalDrift, inner_sub_right, replay_on_fields]
  rfl

/-- The row evaluates the signed physical terminal observation on every real active input. -/
theorem physicalDrift_eq (interior : List Visit) (x : Coord .center) :
    physicalDrift interior x = (fun i => (driftRow interior i : ℝ)) ⬝ᵥ x := by
  rw [physicalDrift_read, endpointRow_correct, centerRead_apply, ← sub_dotProduct]
  congr 1
  ext i
  exact (Rat.cast_sub _ _).symm

/-- Five physical returns. The two middle words cross the direct bridge in opposite
directions. The last word makes two excursions to fan 1 through the center. -/
def probe : Fin 5 → List Visit :=
  ![[.outer .one], [.outer .three], [.outer .one, .outer .three],
    [.outer .three, .outer .one], [.outer .one, .center, .outer .one]]

def probeRows : Gram := fun i => driftRow (probe i)

private def evaluatedRows : Gram :=
  ![(1 / 13781160 : ℚ) • ![-76225, 152450, 427208, 152450, 427208],
    (1 / 13781160 : ℚ) • ![280405, 694568, 560810, 694568, 560810],
    (1 / 44761857427241100 : ℚ) •
      ![798820141297987, 2479886649338281, 2509481343965883, 2405870998405829, 2509481343965883],
    (1 / 44761857427241100 : ℚ) •
      ![529015141244573, 2621736735935883, 2940786795914701, 2621736735935883, 2875166090189009],
    (1 / 7913348789400 : ℚ) •
      ![-60287334495, 120574668990, 340023557816, 120574668990, 340023557816]]

private theorem probeRows_eval : probeRows = evaluatedRows := by
  decide +kernel

/-- This determinant uses the endpoint difference on each word, including both direct
bridges. No independent observation of the initial read is required. -/
theorem probeRows_det : probeRows.det =
    -865401323599792906660708323271 / 2621007613188244604986144337516088716718750 := by
  rw [probeRows_eval]
  decide +kernel

/-- Any representation from which these five signed terminal reads can be recovered
distinguishes every pair of real center inputs. -/
theorem summary_injective {S : Type*} (encode : Coord .center → S)
    (decode : Fin 5 → S → ℝ)
    (exactRead : ∀ i x, decode i (encode x) = physicalDrift (probe i) x) :
    Function.Injective encode := by
  let M := (Rat.castHom ℝ).mapMatrix probeRows
  have unit : IsUnit M := by
    apply M.isUnit_iff_isUnit_det.mpr
    apply isUnit_iff_ne_zero.mpr
    change ((Rat.castHom ℝ).mapMatrix probeRows).det ≠ 0
    rw [← RingHom.map_det, probeRows_det]
    norm_num
  intro x y same
  apply mulVec_injective_of_isUnit unit
  funext i
  change (fun j => (driftRow (probe i) j : ℝ)) ⬝ᵥ x =
    (fun j => (driftRow (probe i) j : ℝ)) ⬝ᵥ y
  rw [← physicalDrift_eq, ← physicalDrift_eq, ← exactRead, ← exactRead, same]

/-- The five physical terminal drifts jointly determine the initial active coordinates. -/
theorem probe_drifts_separate {x y : Coord .center}
    (same : ∀ i, physicalDrift (probe i) x = physicalDrift (probe i) y) : x = y :=
  (summary_injective (fun u i => physicalDrift (probe i) u) (fun i v => v i)
    (fun _ _ => rfl)) (funext same)

/-- In particular, the three-dimensional central quotient cannot replay the full
direct-bridge language. This lower bound allows arbitrary word-dependent decoders. -/
theorem summary_dimension {d : ℕ} (encode : Coord .center →ₗ[ℝ] (Fin d → ℝ))
    (decode : Fin 5 → (Fin d → ℝ) → ℝ)
    (exactRead : ∀ i x, decode i (encode x) = physicalDrift (probe i) x) :
    5 ≤ d := by
  simpa [Coord] using
    (LinearMap.finrank_le_finrank_of_injective (summary_injective encode decode exactRead))

/-- Even detecting whether the terminal drift vanishes on each probe needs five
coordinates in a linear summary. On its kernel every detector sees the zero input. -/
theorem zero_detection_dimension {d : ℕ} (encode : Coord .center →ₗ[ℝ] (Fin d → ℝ))
    (detect : Fin 5 → (Fin d → ℝ) → Prop)
    (exactZero : ∀ i x, detect i (encode x) ↔ physicalDrift (probe i) x = 0) :
    5 ≤ d := by
  have atZero (i : Fin 5) : physicalDrift (probe i) 0 = 0 := by simp [physicalDrift_eq]
  have inj : Function.Injective encode := by
    intro x y same
    apply sub_eq_zero.mp
    apply probe_drifts_separate
    intro i
    rw [atZero]
    apply (exactZero i (x - y)).mp
    rw [map_sub, same, sub_self, ← map_zero encode]
    exact (exactZero i 0).mpr (atZero i)
  simpa [Coord] using LinearMap.finrank_le_finrank_of_injective inj

/-- Squaring the terminal read still requires five coordinates in a linear summary. -/
theorem squared_drift_dimension {d : ℕ} (encode : Coord .center →ₗ[ℝ] (Fin d → ℝ))
    (decode : Fin 5 → (Fin d → ℝ) → ℝ)
    (exactSquare : ∀ i x, decode i (encode x) = physicalDrift (probe i) x ^ 2) :
    5 ≤ d := by
  apply zero_detection_dimension encode (fun i y => decode i y = 0)
  intro i x
  simp [exactSquare]

/-- Exact statewise yes/no gain decisions at the positive rational thresholds
`1 / (n + 1)` also require five coordinates. The comparison is cross-multiplied
against the full physical loss, so it applies at zero loss. -/
theorem gain_comparison_dimension {d : ℕ} (encode : Coord .center →ₗ[ℝ] (Fin d → ℝ))
    (accepts : Fin 5 → (Fin d → ℝ) → ℕ → Prop)
    (exactCompare : ∀ i x n, accepts i (encode x) n ↔
      ((n : ℝ) + 1) * physicalDrift (probe i) x ^ 2 ≤
        (etaSq : ℝ) * (2 * loss (physicalReturn (probe i)) (state .center x))) :
    5 ≤ d := by
  apply zero_detection_dimension encode (fun i s => ∀ n, accepts i s n)
  intro i x
  let budget := (etaSq : ℝ) * (2 * loss (physicalReturn (probe i)) (state .center x))
  have budget_nonneg : 0 ≤ budget := by
    have eta : 0 ≤ (etaSq : ℝ) := by rw [etaSq_value]; norm_num
    exact mul_nonneg eta (mul_nonneg (by norm_num) (loss_nonnegative _ _))
  constructor
  · intro allAccepted
    by_contra nonzero
    have positive := sq_pos_of_ne_zero nonzero
    obtain ⟨n, larger⟩ := exists_nat_gt (budget / physicalDrift (probe i) x ^ 2)
    have violated := (div_lt_iff₀ positive).mp larger
    have accepted : ((n : ℝ) + 1) * physicalDrift (probe i) x ^ 2 ≤ budget :=
      (exactCompare i x n).mp (allAccepted n)
    linarith [show (n : ℝ) * physicalDrift (probe i) x ^ 2 ≤
        ((n : ℝ) + 1) * physicalDrift (probe i) x ^ 2 by
      exact mul_le_mul_of_nonneg_right (by linarith) positive.le]
  · intro silent n
    apply (exactCompare i x n).mpr
    simpa [silent] using budget_nonneg

/-- Interior visits for a word that returns to the center between peripheral visits. -/
def centralVisits (word : List Peripheral) : List Visit :=
  (word.map Visit.outer).intersperse .center

/-- The columns are the two invisible center directions benchmark. -/
def hiddenBasis : Matrix (Fin 5) (Fin 2) ℚ :=
  !![0, 0; -1, 0; 0, -1; 1, 0; 0, 1]

noncomputable def hiddenState (z : Fin 2 → ℝ) : Coord .center :=
  hiddenBasis.map (Rat.castHom ℝ) *ᵥ z

private def hiddenStep : Peripheral → Matrix (Fin 2) (Fin 2) ℚ
  | .one => diagonal ![2023 / 4190, 1]
  | .three => diagonal ![1, 2023 / 4190]

private theorem step_hidden (p : Peripheral) :
    (transferMatrix .center (.outer p) * transferMatrix (.outer p) .center) * hiddenBasis =
      hiddenBasis * hiddenStep p := by
  cases p <;> simp only [← mulᵣ_eq] <;> decide +kernel

private theorem read_hidden : f ᵥ* hiddenBasis = 0 := by decide +kernel

private theorem pull_excursion_hidden (row : Coordinates) (p : Peripheral) :
    ((row ᵥ* transferMatrix .center (.outer p)) ᵥ* transferMatrix (.outer p) .center) ᵥ*
      hiddenBasis = (row ᵥ* hiddenBasis) ᵥ* hiddenStep p := by
  rw [vecMul_vecMul row, vecMul_vecMul row, step_hidden, ← vecMul_vecMul]

private theorem endpoint_central_hidden (word : List Peripheral) :
    endpointRow .center (centralVisits word) ᵥ* hiddenBasis = 0 := by
  induction word with
  | nil =>
    change (f ᵥ* (1 : Gram)) ᵥ* hiddenBasis = 0
    rw [vecMul_one, read_hidden]
  | cons p rest ih =>
    cases rest with
    | nil =>
      change ((f ᵥ* transferMatrix .center (.outer p)) ᵥ* transferMatrix (.outer p) .center) ᵥ*
        hiddenBasis = 0
      rw [pull_excursion_hidden, read_hidden, zero_vecMul]
    | cons q rest =>
      change (((endpointRow .center (centralVisits (q :: rest))) ᵥ*
        transferMatrix .center (.outer p)) ᵥ* transferMatrix (.outer p) .center) ᵥ* hiddenBasis = 0
      rw [pull_excursion_hidden, ih, zero_vecMul]

private theorem physicalDrift_hidden (interior : List Visit) (z : Fin 2 → ℝ) :
    physicalDrift interior (hiddenState z) = realVec (driftRow interior ᵥ* hiddenBasis) ⬝ᵥ z := by
  rw [physicalDrift_eq, hiddenState, dotProduct_mulVec]
  congr 1
  exact funext fun j => ((Rat.castHom ℝ).map_vecMul hiddenBasis (driftRow interior) j).symm

/-- The signed terminal read vanishes on this plane for every center-only word. -/
theorem center_only_blind (word : List Peripheral) (z : Fin 2 → ℝ) :
    physicalDrift (centralVisits word) (hiddenState z) = 0 := by
  rw [physicalDrift_hidden, driftRow, sub_vecMul, endpoint_central_hidden, read_hidden, sub_zero]
  simp [realVec]

/-- Switching via a direct bridge reveals one hidden coordinate in each orientation. -/
theorem direct_bridge_reads (z : Fin 2 → ℝ) :
    physicalDrift (probe 2) (hiddenState z) = (-483370673 / 292324243275 : ℝ) * z 0 ∧
    physicalDrift (probe 3) (hiddenState z) = (-428546183 / 292324243275 : ℝ) * z 1 := by
  have rows : probeRows 2 ᵥ* hiddenBasis = ![-483370673 / 292324243275, 0] ∧
      probeRows 3 ᵥ* hiddenBasis = ![0, -428546183 / 292324243275] := by
    rw [probeRows_eval]
    decide +kernel
  simp only [physicalDrift_hidden]
  change realVec (probeRows 2 ᵥ* hiddenBasis) ⬝ᵥ z = _ ∧
    realVec (probeRows 3 ᵥ* hiddenBasis) ⬝ᵥ z = _
  rw [rows.1, rows.2]
  norm_num [realVec, dotProduct, Fin.sum_univ_two]

/-- The central blind subspace is exactly the displayed plane. The direct reads
recover its two coordinates once the three central probe drifts vanish. -/
theorem central_blind_iff (x : Coord .center) :
    (∀ word, physicalDrift (centralVisits word) x = 0) ↔
      ∃ z : Fin 2 → ℝ, x = hiddenState z := by
  constructor
  · intro blind
    let z : Fin 2 → ℝ := ![physicalDrift (probe 2) x / (-483370673 / 292324243275),
      physicalDrift (probe 3) x / (-428546183 / 292324243275)]
    refine ⟨z, probe_drifts_separate ?_⟩
    intro i
    fin_cases i
    · exact (blind [.one]).trans (center_only_blind [.one] z).symm
    · exact (blind [.three]).trans (center_only_blind [.three] z).symm
    · change physicalDrift (probe 2) x = physicalDrift (probe 2) (hiddenState z)
      rw [(direct_bridge_reads z).1]
      change _ = (-483370673 / 292324243275) * (physicalDrift (probe 2) x / _)
      ring
    · change physicalDrift (probe 3) x = physicalDrift (probe 3) (hiddenState z)
      rw [(direct_bridge_reads z).2]
      change _ = (-428546183 / 292324243275) * (physicalDrift (probe 3) x / _)
      ring
    · exact (blind [.one, .one]).trans (center_only_blind [.one, .one] z).symm
  · rintro ⟨z, rfl⟩ word
    exact center_only_blind word z

/-- Agreement with zero under every center-only word leaves either direct terminal read free. -/
theorem center_only_tests_miss_direct :
    ∃ x : Coord .center, (∀ word, physicalDrift (centralVisits word) x = 0) ∧
      physicalDrift (probe 2) x ≠ 0 ∧ physicalDrift (probe 3) x ≠ 0 := by
  let z : Fin 2 → ℝ := ![1, 1]
  refine ⟨hiddenState z, fun word => center_only_blind word z, ?_, ?_⟩
  · rw [(direct_bridge_reads z).1]
    norm_num [z]
  · rw [(direct_bridge_reads z).2]
    norm_num [z]

/-- Two successive physical excursions have opposite nonzero signed drifts on this
input. The resulting zero terminal drift would be lost by summing their squares. -/
theorem prefix_cancellation :
    ∃ x : Coord .center,
      let y := replay transfer.toTransfer .center (centralVisits [.three]) x
      physicalDrift (centralVisits [.three]) x = 15771 / 8 ∧
      physicalDrift (centralVisits [.one]) y = -15771 / 8 ∧
      physicalDrift (centralVisits [.three, .one]) x = 0 := by
  let v : Coordinates := ![26591, 61680, -58817, 61680, -58817]
  have values : driftRow (centralVisits [.three]) ⬝ᵥ v = 15771 / 8 ∧
      driftRow (centralVisits [.three, .one]) ⬝ᵥ v = 0 := by decide +kernel
  let x := realVec v
  let y := replay transfer.toTransfer .center (centralVisits [.three]) x
  have value (interior : List Visit) :
      physicalDrift interior x = ((driftRow interior ⬝ᵥ v : ℚ) : ℝ) := by
    rw [physicalDrift_eq]
    exact ((Rat.castHom ℝ).map_dotProduct (driftRow interior) v).symm
  have first : physicalDrift (centralVisits [.three]) x = 15771 / 8 := by
    rw [value, values.1]
    norm_num
  have whole : physicalDrift (centralVisits [.three, .one]) x = 0 := by
    rw [value, values.2, Rat.cast_zero]
  refine ⟨x, first, ?_, whole⟩
  have telescope : physicalDrift (centralVisits [.three, .one]) x =
      physicalDrift (centralVisits [.three]) x + physicalDrift (centralVisits [.one]) y := by
    simp only [physicalDrift_read]
    change centerRead (replay transfer.toTransfer .center (centralVisits [.one]) y) - centerRead x =
      (centerRead y - centerRead x) + _
    ring
  linarith

/-- On the center-to-fan-1 transfer of a single active basis vector, evaluating the
input in the target Gram reverses the sign of the full squared-norm loss. -/
theorem source_metric_swap :
    let x : Coordinates := ![0, 0, 1, 0, 0]
    let y := transferMatrix (.outer .one) .center *ᵥ x
    x ⬝ᵥ (WhitneyFiniteReturnControls.G0 *ᵥ x) -
      y ⬝ᵥ (WhitneyFiniteReturnControls.G1 *ᵥ y) = 314836 / 1722645 ∧
    x ⬝ᵥ (WhitneyFiniteReturnControls.G1 *ᵥ x) -
      y ⬝ᵥ (WhitneyFiniteReturnControls.G1 *ᵥ y) = -463301 / 6890580 := by
  dsimp only
  simp only [← dotProductᵣ_eq, ← mulVecᵣ_eq]
  decide +kernel

end Max.TerminalGainCounterexamples

/-- info: 'Max.TerminalGainCounterexamples.gain_comparison_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TerminalGainCounterexamples.gain_comparison_dimension

/-- info: 'Max.TerminalGainCounterexamples.central_blind_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TerminalGainCounterexamples.central_blind_iff

/-- info: 'Max.TerminalGainCounterexamples.prefix_cancellation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TerminalGainCounterexamples.prefix_cancellation
