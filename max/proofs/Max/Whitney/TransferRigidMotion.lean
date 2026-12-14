import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Rigid-motion probes of a sparse, rational velocity interpolation in a common Cartesian chart.
Loads on the declared target coordinates are independent scalar integrated forces. Their dual
velocities and their forces use the same signed directions. -/

namespace Max.TransferRigidMotion

open Matrix
open scoped BigOperators

set_option autoImplicit false

abbrev Vec3 (R : Type*) := Fin 3 → R
abbrev Probe := Fin 3 ⊕ Fin 3

/-- A signed Cartesian sample of velocity and its conjugate force, at a registered point. -/
structure Sample (R : Type*) where
  position : Vec3 R
  axis : Fin 3
  reversed : Bool

def Sample.toRat (sample : Sample ℤ) : Sample ℚ where
  position := fun axis => sample.position axis
  axis := sample.axis
  reversed := sample.reversed

def direction {R : Type*} [CommRing R] (sample : Sample R) : Vec3 R :=
  fun axis => if axis = sample.axis then (if sample.reversed then -1 else 1) else 0

def cross {R : Type*} [CommRing R] (a b : Vec3 R) : Vec3 R :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Virtual velocities for positive unit translations followed by positive unit rotations.
The scalar triple product writes the rotation probe as the moment of the signed direction. -/
def probeValue {R : Type*} [CommRing R] (origin : Vec3 R) (sample : Sample R) : Probe → R :=
  Sum.elim (direction sample) (cross (sample.position - origin) (direction sample))

private theorem probe_word_bound (sample : Sample ℤ) (probe : Probe)
    (coordinates : ∀ axis, |sample.position axis| ≤ (2 ^ 63 : ℤ)) :
    |probeValue 0 sample probe| ≤ (2 ^ 63 : ℤ) := by
  rcases sample with ⟨position, axis, reversed⟩
  rcases probe with translation | rotation
  · simp only [probeValue, Sum.elim_inl, direction]
    split_ifs <;> norm_num
  · change ∀ k, |position k| ≤ (2 ^ 63 : ℤ) at coordinates
    fin_cases axis <;> fin_cases rotation <;> cases reversed <;>
      simp [probeValue, cross, direction] <;> simpa using coordinates _

/-- A widened signed coefficient or unsigned denominator times a probe fits in `i128`.
Signed 64-bit coordinates have magnitude at most `2^63`. -/
theorem scaled_probe_fits_i128 (coefficient : ℤ) (sample : Sample ℤ) (probe : Probe)
    (coefficientBound : |coefficient| < (2 ^ 64 : ℤ))
    (coordinates : ∀ axis, |sample.position axis| ≤ (2 ^ 63 : ℤ)) :
    -(2 ^ 127 : ℤ) ≤ coefficient * probeValue 0 sample probe ∧
      coefficient * probeValue 0 sample probe < (2 ^ 127 : ℤ) := by
  have valueBound := probe_word_bound sample probe coordinates
  have bound : |coefficient * probeValue 0 sample probe| ≤ (2 ^ 64 - 1 : ℤ) * 2 ^ 63 := by
    rw [abs_mul]
    exact mul_le_mul (by omega) valueBound (abs_nonneg _) (by norm_num)
  have bounds := abs_le.mp bound
  norm_num at bounds ⊢
  omega

/-- Each row reads one signed resultant or torque component from the integrated loads. -/
def momentRows {slots : Type*} (origin : Vec3 ℚ) (samples : slots → Sample ℚ) :
    Matrix Probe slots ℚ :=
  Matrix.of fun probe slot => probeValue origin (samples slot) probe

def rigidVelocity {slots : Type*} (origin translation spin : Vec3 ℚ)
    (samples : slots → Sample ℚ) (slot : slots) : ℚ :=
  direction (samples slot) ⬝ᵥ (translation + cross spin ((samples slot).position - origin))

/-- The transposed moment rows are the traces of the six rigid velocity modes. -/
theorem rigidVelocity_eq_transpose {slots : Type*} (origin translation spin : Vec3 ℚ)
    (samples : slots → Sample ℚ) :
    rigidVelocity origin translation spin samples =
      (momentRows origin samples)ᵀ *ᵥ Sum.elim translation spin := by
  funext slot
  let s := samples slot
  let offset := s.position - origin
  change direction s ⬝ᵥ (translation + cross spin offset) =
    ∑ p : Probe, probeValue origin s p * Sum.elim translation spin p
  rw [Fintype.sum_sum_type]
  simp [probeValue, cross, dotProduct, Fin.sum_univ_three, offset]
  ring

def resultant {slots : Type*} [Fintype slots] (samples : slots → Sample ℚ)
    (forces : slots → ℚ) : Vec3 ℚ :=
  fun axis => ∑ slot, direction (samples slot) axis * forces slot

def torque {slots : Type*} [Fintype slots] (origin : Vec3 ℚ) (samples : slots → Sample ℚ)
    (forces : slots → ℚ) : Vec3 ℚ :=
  fun axis => ∑ slot,
    cross ((samples slot).position - origin) (fun i => direction (samples slot) i * forces slot) axis

theorem momentRows_resultant {slots : Type*} [Fintype slots] (origin : Vec3 ℚ)
    (samples : slots → Sample ℚ) (forces : slots → ℚ) (axis : Fin 3) :
    (momentRows origin samples *ᵥ forces) (.inl axis) = resultant samples forces axis := rfl

theorem momentRows_torque {slots : Type*} [Fintype slots] (origin : Vec3 ℚ)
    (samples : slots → Sample ℚ) (forces : slots → ℚ) (axis : Fin 3) :
    (momentRows origin samples *ᵥ forces) (.inr axis) = torque origin samples forces axis := by
  unfold Matrix.mulVec dotProduct torque
  apply Finset.sum_congr rfl
  intro slot _
  fin_cases axis <;> simp [momentRows, probeValue, cross] <;> ring

/-- Shifting the common origin subtracts its cross product with the resultant. -/
theorem torque_change_origin {slots : Type*} [Fintype slots] (origin : Vec3 ℚ)
    (samples : slots → Sample ℚ) (forces : slots → ℚ) :
    torque origin samples forces = torque 0 samples forces - cross origin (resultant samples forces) := by
  have sub_left (x y z : Vec3 ℚ) : cross (x - y) z = cross x z - cross y z := by
    funext axis
    fin_cases axis <;> simp [cross] <;> ring
  have sum_cross (axis : Fin 3) :
      (∑ slot, cross origin (fun i => direction (samples slot) i * forces slot) axis) =
        cross origin (resultant samples forces) axis := by
    fin_cases axis <;> simp [cross, resultant, Finset.sum_sub_distrib, Finset.mul_sum]
  funext axis
  simp only [torque, sub_zero, sub_left, Pi.sub_apply, Finset.sum_sub_distrib, sum_cross]

/-- On integrated force coordinates the transpose pairs exactly with interpolation. -/
theorem transpose_work {native target : Nat} (interpolation : Matrix (Fin target) (Fin native) ℚ)
    (velocity : Fin native → ℚ) (force : Fin target → ℚ) :
    force ⬝ᵥ (interpolation *ᵥ velocity) = (interpolationᵀ *ᵥ force) ⬝ᵥ velocity := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- Quadrature converts force densities into the integrated work pairing on each layout. -/
theorem weighted_transpose_work {native target : Nat}
    (interpolation : Matrix (Fin target) (Fin native) ℚ)
    (scatter : Matrix (Fin native) (Fin target) ℚ)
    (nativeWeights : Fin native → ℚ) (targetWeights : Fin target → ℚ)
    (weighted : diagonal nativeWeights * scatter = interpolationᵀ * diagonal targetWeights)
    (velocity : Fin native → ℚ) (density : Fin target → ℚ) :
    (diagonal targetWeights *ᵥ density) ⬝ᵥ (interpolation *ᵥ velocity) =
      (diagonal nativeWeights *ᵥ (scatter *ᵥ density)) ⬝ᵥ velocity := by
  rw [transpose_work, mulVec_mulVec, mulVec_mulVec, weighted]

/-- Reproducing the six columns reproduces every translation and angular velocity. -/
theorem reproduces_rigidVelocity {native target : Nat} (origin translation spin : Vec3 ℚ)
    (source : Fin native → Sample ℚ) (destination : Fin target → Sample ℚ)
    (interpolation : Matrix (Fin target) (Fin native) ℚ)
    (columns : interpolation * (momentRows origin source)ᵀ = (momentRows origin destination)ᵀ) :
    interpolation *ᵥ rigidVelocity origin translation spin source =
      rigidVelocity origin translation spin destination := by
  rw [rigidVelocity_eq_transpose, rigidVelocity_eq_transpose, mulVec_mulVec, columns]

/-- Reproducing the rigid-velocity columns is equivalent to preserving the resultant and torque
rows under the transpose on every load in the declared coordinate space. -/
theorem rigid_columns_iff_force_and_torque {native target : Nat} (origin : Vec3 ℚ)
    (source : Fin native → Sample ℚ) (destination : Fin target → Sample ℚ)
    (interpolation : Matrix (Fin target) (Fin native) ℚ) :
    interpolation * (momentRows origin source)ᵀ = (momentRows origin destination)ᵀ ↔
      ∀ force : Fin target → ℚ,
        resultant source (interpolationᵀ *ᵥ force) = resultant destination force ∧
        torque origin source (interpolationᵀ *ᵥ force) = torque origin destination force := by
  have transpose_iff :
      interpolation * (momentRows origin source)ᵀ = (momentRows origin destination)ᵀ ↔
        momentRows origin source * interpolationᵀ = momentRows origin destination := by
    constructor <;> intro equality <;>
      simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose equality
  rw [transpose_iff]
  constructor
  · intro rows force
    have action : momentRows origin source *ᵥ (interpolationᵀ *ᵥ force) =
        momentRows origin destination *ᵥ force := by rw [mulVec_mulVec, rows]
    exact ⟨funext (fun axis => by simpa only [momentRows_resultant] using congrFun action (.inl axis)),
      funext (fun axis => by simpa only [momentRows_torque] using congrFun action (.inr axis))⟩
  · intro preserves
    have action (force : Fin target → ℚ) :
        (momentRows origin source * interpolationᵀ) *ᵥ force =
          momentRows origin destination *ᵥ force := by
      rw [← mulVec_mulVec]
      funext probe
      rcases probe with axis | axis
      · simpa only [momentRows_resultant] using congrFun (preserves force).1 axis
      · simpa only [momentRows_torque] using congrFun (preserves force).2 axis
    ext probe slot
    simpa only [mulVec_single_one, col_apply] using congrFun (action (Pi.single slot 1)) probe

/-- Sparse rows with range-checked native indices. A native index can occur repeatedly. -/
structure SparseRows (native target : Nat) where
  count : Fin target → Nat
  index : (row : Fin target) → Fin (count row) → Fin native
  weight : (row : Fin target) → Fin (count row) → ℤ

namespace SparseRows

variable {native target : Nat} (rows : SparseRows native target)

/-- Dense mathematical interpolation with a shared coefficient denominator. -/
def interpolation (denominator : ℕ) : Matrix (Fin target) (Fin native) ℚ :=
  Matrix.of fun row slot => ∑ term, if slot = rows.index row term then
    (rows.weight row term : ℚ) / (denominator : ℚ) else 0

/-- One integer numerator read for a row and probe, after valid bounded arithmetic. -/
def numerator (velocity : Fin native → ℤ) (row : Fin target) : ℤ :=
  ∑ term, rows.weight row term * velocity (rows.index row term)

private theorem interpolation_apply (denominator : ℕ) (velocity : Fin native → ℚ)
    (row : Fin target) : (rows.interpolation denominator *ᵥ velocity) row =
      (∑ term, (rows.weight row term : ℚ) * velocity (rows.index row term)) / (denominator : ℚ) := by
  unfold Matrix.mulVec dotProduct interpolation
  simp only [of_apply, Finset.sum_mul]
  rw [Finset.sum_comm, div_eq_mul_inv (∑ term, _) _, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro term _
  rw [show (∑ slot, (if slot = rows.index row term then
      (rows.weight row term : ℚ) / (denominator : ℚ) else 0) * velocity slot) =
      (rows.weight row term : ℚ) / (denominator : ℚ) * velocity (rows.index row term) by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]]
  rw [div_eq_mul_inv]
  ac_rfl

/-- Exact unbounded comparison underlying the checked integer row accumulation. -/
def check (denominator : ℕ) (source : Fin native → Sample ℤ)
    (destination : Fin target → Sample ℤ) : Bool :=
  decide (0 < denominator ∧ ∀ row probe,
    rows.numerator (fun slot => probeValue 0 (source slot) probe) row =
      (denominator : ℤ) * probeValue 0 (destination row) probe)

private def checkedSum (acc : ℤ) : List ℤ → Option ℤ
  | [] => some acc
  | term :: remaining =>
    let next := acc + term
    if -(2 ^ 127 : ℤ) ≤ next ∧ next < 2 ^ 127 then checkedSum next remaining else none

private theorem checkedSum_sound (terms : List ℤ) {acc result : ℤ}
    (success : checkedSum acc terms = some result) : result = acc + terms.sum := by
  induction terms generalizing acc with
  | nil => simpa [checkedSum] using success.symm
  | cons term remaining ih =>
    simp only [checkedSum] at success
    split at success
    · simpa only [List.sum_cons, add_assoc] using ih success
    · contradiction

/-- Check each numerator with the signed 128-bit running sum. The term products are exact. -/
def checkBounded (denominator : ℕ) (source : Fin native → Sample ℤ)
    (destination : Fin target → Sample ℤ) : Bool :=
  decide (0 < denominator ∧ ∀ row probe,
    checkedSum 0 (List.ofFn fun term => rows.weight row term *
      probeValue 0 (source (rows.index row term)) probe) =
        some ((denominator : ℤ) * probeValue 0 (destination row) probe))

/-- Refusing a wide running sum cannot admit a failed exact row comparison. -/
theorem check_of_bounded (denominator : ℕ) (source : Fin native → Sample ℤ)
    (destination : Fin target → Sample ℤ) (success : rows.checkBounded denominator source destination = true) :
    rows.check denominator source destination = true := by
  rw [checkBounded, decide_eq_true_eq] at success
  rw [check, decide_eq_true_eq]
  refine ⟨success.1, fun row probe => ?_⟩
  simpa only [numerator, List.sum_ofFn, zero_add] using
    (checkedSum_sound _ (success.2 row probe)).symm

private theorem direction_toRat (sample : Sample ℤ) (axis : Fin 3) :
    direction sample.toRat axis = (↑(direction sample axis : ℤ) : ℚ) := by
  unfold direction Sample.toRat
  split_ifs <;> norm_num

private theorem probeValue_toRat (sample : Sample ℤ) (probe : Probe) :
    probeValue 0 sample.toRat probe = (↑(probeValue 0 sample probe : ℤ) : ℚ) := by
  have position (axis : Fin 3) : sample.toRat.position axis = (sample.position axis : ℚ) := rfl
  rcases probe with axis | axis
  · exact direction_toRat sample axis
  · fin_cases axis <;> simp [probeValue, cross, direction_toRat, position]

/-- Clearing the common positive denominator gives exactly the six matrix column comparisons. -/
theorem check_iff_rigid_columns (denominator : ℕ) (positive : 0 < denominator)
    (source : Fin native → Sample ℤ) (destination : Fin target → Sample ℤ) :
    rows.check denominator source destination = true ↔
      rows.interpolation denominator * (momentRows 0 fun i => (source i).toRat)ᵀ =
        (momentRows 0 fun i => (destination i).toRat)ᵀ := by
  have denominator_ne_zero : (denominator : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  have entry (row : Fin target) (probe : Probe) :
      (rows.interpolation denominator * (momentRows 0 fun i => (source i).toRat)ᵀ) row probe =
        ((momentRows 0 fun i => (destination i).toRat)ᵀ) row probe ↔
        rows.numerator (fun slot => probeValue 0 (source slot) probe) row =
          (denominator : ℤ) * probeValue 0 (destination row) probe := by
    change (rows.interpolation denominator *ᵥ fun slot =>
      probeValue 0 (source slot).toRat probe) row = probeValue 0 (destination row).toRat probe ↔ _
    rw [interpolation_apply, div_eq_iff denominator_ne_zero]
    rw [mul_comm _ (denominator : ℚ)]
    simp only [probeValue_toRat, numerator]
    norm_cast
  rw [check, decide_eq_true_eq]
  constructor
  · rintro ⟨_, equality⟩
    exact Matrix.ext (fun row probe => (entry row probe).2 (equality row probe))
  · intro equality
    exact ⟨positive, fun row probe => (entry row probe).1 (congrFun (congrFun equality row) probe)⟩

/-- Exact admission characterizes force and torque preservation about every common origin.
The transpose, using the very same sparse rows, also preserves discrete work. -/
theorem check_iff_force_and_torque (denominator : ℕ) (positive : 0 < denominator)
    (source : Fin native → Sample ℤ) (destination : Fin target → Sample ℤ) :
    rows.check denominator source destination = true ↔
      ∀ (origin : Vec3 ℚ) (force : Fin target → ℚ),
        resultant (fun i => (source i).toRat) ((rows.interpolation denominator)ᵀ *ᵥ force) =
          resultant (fun i => (destination i).toRat) force ∧
        torque origin (fun i => (source i).toRat) ((rows.interpolation denominator)ᵀ *ᵥ force) =
          torque origin (fun i => (destination i).toRat) force := by
  rw [check_iff_rigid_columns _ _ positive, rigid_columns_iff_force_and_torque]
  constructor
  · intro at_zero origin force
    obtain ⟨force_eq, torque_eq⟩ := at_zero force
    refine ⟨force_eq, ?_⟩
    rw [torque_change_origin origin (fun i => (source i).toRat),
      torque_change_origin origin (fun i => (destination i).toRat), force_eq, torque_eq]
  · intro all_origins
    exact all_origins 0

end SparseRows

section Example

private def vertical (x : ℤ) : Sample ℤ := ⟨![x, 0, 0], 1, false⟩

private def nodes : Fin 2 → Sample ℤ := ![vertical 0, vertical 4]
private def face : Fin 1 → Sample ℤ := fun _ => vertical 3

private def twoPointRows (first second : ℤ) : SparseRows 2 1 where
  count _ := 2
  index _ term := term
  weight _ := ![first, second]

/-- Quarter-unit coordinates and arithmetic mean weights preserve the vertical force on a
unit target load. The torque is one half instead of three quarters. -/
theorem arithmetic_mean_counterexample :
    let rows := twoPointRows 1 1
    let unitLoad : Fin 1 → ℚ := fun _ => 1
    let transferred := (rows.interpolation 2)ᵀ *ᵥ unitLoad
    rows.checkBounded 2 nodes face = false ∧
      resultant (fun i => (nodes i).toRat) transferred = resultant (fun i => (face i).toRat) unitLoad ∧
      torque 0 (fun i => (nodes i).toRat) transferred 2 / 4 = 1 / 2 ∧
      torque 0 (fun i => (face i).toRat) unitLoad 2 / 4 = 3 / 4 := by decide +kernel

/-- Barycentric weights read both rigid probes at the same target location. -/
theorem barycentric_row_accepts : (twoPointRows 1 3).checkBounded 4 nodes face = true := by
  decide +kernel

end Example

end Max.TransferRigidMotion

/-- info: 'Max.TransferRigidMotion.weighted_transpose_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.TransferRigidMotion.weighted_transpose_work

/-- info: 'Max.TransferRigidMotion.SparseRows.check_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.TransferRigidMotion.SparseRows.check_of_bounded

/--
info: 'Max.TransferRigidMotion.SparseRows.check_iff_force_and_torque' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Max.TransferRigidMotion.SparseRows.check_iff_force_and_torque

/-- info: 'Max.TransferRigidMotion.arithmetic_mean_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.TransferRigidMotion.arithmetic_mean_counterexample

/-- info: 'Max.TransferRigidMotion.barycentric_row_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.TransferRigidMotion.barycentric_row_accepts
