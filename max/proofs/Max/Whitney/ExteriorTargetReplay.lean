import Max.BackwardEuler.BoundaryWitnessBudget
import Max.Whitney.ExteriorTargetRecord
import Max.BackwardEuler.PassiveExteriorFamily

/-! The exterior cancellation root record, its physical binding, and the fixed-width witness profile. -/

namespace Max.ExteriorTargetReplay

set_option autoImplicit false

open ExteriorTargetRecord
open PassiveExteriorFamily (ActivePort Port Coord Gauge State)

/-- The root `a` and `b` rows of the original defect, the root column directory, and the target. -/
def rootRecord : Record ℚ Bool Port Unit where
  defect
    | false, .a => 3 / 4
    | false, .b => -1 / 4
    | false, .c => -1 / 8
    | true, .a => -1 / 4
    | true, .b => 1 / 4
    | true, .c => 1 / 8
    | _, _ => 0
  target
    | _, .a => 1 / 2
    | _, _ => 0
  factor _ _ := 1

theorem root_record_checked : rootRecord.check = true := by
  apply rootRecord.check_eq_true.mpr
  ext i j
  cases i
  cases j <;> norm_num [Matrix.mul_apply, rootRecord]

noncomputable section

variable {n : ℕ} [NeZero n]

def rowIds (n : ℕ) [NeZero n] : Bool ↪ Coord n where
  toFun i := (0, if i then .b else .a)
  inj' := by
    intro i j h
    cases i <;> cases j <;> simp at h ⊢

def columnIds (n : ℕ) [NeZero n] : Port ↪ Coord n where
  toFun p := (0, p)
  inj' := fun _ _ h => congrArg Prod.snd h

def rootKept (n : ℕ) : Finset (Coord n) :=
  Finset.univ.filter (PassiveExteriorFamily.retained 0)

omit [NeZero n] in
theorem root_projection : projection (K := ℝ) (rootKept n) = PassiveExteriorFamily.mask 0 := by
  ext x i
  simp [projection, rootKept]

def physicalTarget : State n →ₗ[ℝ] (Unit → ℝ) :=
  LinearMap.pi fun _ => PassiveExteriorFamily.target

def realRecord : Record ℝ Bool Port Unit := rootRecord.map (Rat.castHom ℝ)

theorem rootBinding (σ : Gauge n) (δ : ℝ) :
    Binding realRecord (rowIds n) (columnIds n) (rootKept n)
      (PassiveExteriorFamily.defect σ δ) physicalTarget where
  retained i := by
    cases i <;> simp [rootKept, rowIds, PassiveExteriorFamily.retained, PassiveExteriorFamily.seamIndex]
  defect := by
    constructor
    · intro p
      funext i
      have rows := PassiveExteriorFamily.root_rows σ δ (Pi.single ((0 : Fin n), p) 1)
      cases i <;> cases p <;>
        norm_num [rowIds, columnIds, LinearMap.funLeft, rows.1, rows.2, realRecord,
          Record.map, rootRecord, Matrix.col, Pi.single_apply] <;>
        simp
    · intro j hj
      have outside (p : Port) : (Pi.single j 1 : State n) (0, p) = 0 := by
        have unequal : j ≠ ((0 : Fin n), p) := fun same => hj ⟨p, same.symm⟩
        simp [unequal]
      have rows := PassiveExteriorFamily.root_rows σ δ (Pi.single j 1)
      funext i
      cases i <;> simp [rowIds, LinearMap.funLeft, rows.1, rows.2, outside]
  target := by
    constructor
    · intro p
      funext i
      cases p <;> norm_num [columnIds, physicalTarget, realRecord, Record.map, rootRecord,
        Matrix.col, Pi.single_apply] <;> decide
    · intro j hj
      have unequal : j ≠ ((0 : Fin n), Port.a) := fun same => hj ⟨.a, same.symm⟩
      funext i
      simp [physicalTarget, unequal]

theorem replayed_factor_apply (x : State n) (i : Unit) :
    realRecord.factorAt (rowIds n) x i = PassiveExteriorFamily.factor x := by
  simp [Record.factorAt, realRecord, Record.map, rootRecord, Matrix.mulVec, dotProduct,
    LinearMap.funLeft, rowIds, add_comm]

theorem root_replay_sound (σ : Gauge n) (δ : ℝ) :
    LocalResidualTarget.HasTail PassiveExteriorFamily.euclidean PassiveExteriorFamily.euclidean
      (PassiveExteriorFamily.defect σ δ) physicalTarget (PassiveExteriorFamily.mask 0)
      (realRecord.factorAt (rowIds n)) 0 := by
  classical
  rw [← root_projection]
  exact (rootBinding σ δ).hasTail (rootRecord.check_map (Rat.castHom ℝ) root_record_checked)
    PassiveExteriorFamily.euclidean_metric PassiveExteriorFamily.euclidean_metric

omit [NeZero n] in
theorem root_retained_count (long : 1 < n) : (rootKept n).card = 5 := by
  simpa [rootKept] using PassiveExteriorFamily.proper_prefix_rows (n := n) 0 long

end

private def nonzeros {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℚ) : ℕ :=
  (Finset.univ.filter fun ij : I × J => A ij.1 ij.2 ≠ 0).card

private def idBytes : ℕ := 4
private def rationalBytes : ℕ := 8 + 8
private def entryBytes : ℕ := 2 * idBytes + rationalBytes

def factorWitnessBytes : ℕ := nonzeros rootRecord.factor * entryBytes

/-- Allocation under the report layout when every ID and rational fits its field. -/
def cancellationPacketBytes : ℕ :=
  64 + Fintype.card Bool * 4 * idBytes + Fintype.card Port * 3 * idBytes +
    (nonzeros rootRecord.defect + nonzeros rootRecord.target) * entryBytes + factorWitnessBytes +
    rationalBytes + Fintype.card Bool * 3 * idBytes + 32

/-- Active coefficients of the child template used by the passive family. -/
def activeTemplate : Matrix ActivePort ActivePort ℚ :=
  fun i j => PassiveExteriorFamily.child 0 (Pi.single j.physical 1) i.physical

theorem active_template_cast (h : ℝ) (i j : ActivePort) :
    (activeTemplate i j : ℝ) = PassiveExteriorFamily.child h (Pi.single j.physical 1) i.physical := by
  have column : (fun p => ((Pi.single j.physical 1 : Port → ℚ) p : ℝ)) =
      (Pi.single j.physical 1 : Port → ℝ) := by
    funext p
    by_cases same : p = j.physical <;> simp [same]
  rw [activeTemplate, PassiveExteriorFamily.child_rat_cast, Rat.cast_zero, column]
  cases i <;> rfl

/-- Allocation for the active template and two LDL witnesses using its dimension. -/
def templatePacketBytes : ℕ :=
  let dimension := Fintype.card ActivePort
  let witnessEntries := dimension * (dimension + 1) / 2
  64 + nonzeros activeTemplate * entryBytes + entryBytes + rationalBytes +
    2 * witnessEntries * rationalBytes + 32

/-- Allocation with one representable weak parameter and one swap byte per vertex. -/
def descriptorBytes (n : ℕ) : ℕ := 64 + n + 32

theorem packet_profile :
    nonzeros rootRecord.defect = 6 ∧ nonzeros rootRecord.target = 1 ∧
      nonzeros rootRecord.factor = 2 ∧ factorWitnessBytes = 48 ∧
      cancellationPacketBytes = 456 ∧ Fintype.card ActivePort = 5 ∧
      nonzeros activeTemplate = 12 ∧ templatePacketBytes = 904 ∧
      cancellationPacketBytes + templatePacketBytes = 1360 ∧ descriptorBytes 8 = 104 := by
  decide +kernel

theorem descriptor_size (n : ℕ) : descriptorBytes n = n + 96 := by
  unfold descriptorBytes
  omega

private def productsForColumn (p : Port) : ℕ :=
  (Finset.univ.filter fun i => rootRecord.factor () i ≠ 0 ∧ rootRecord.defect i p ≠ 0).card

/-- Arithmetic budget for sparse replay that skips zero terms and starts each nonempty sum
with its first term. `Record.check` uses the finite matrix product. -/
theorem identity_replay_counts :
    (∑ p : Port, productsForColumn p) = 6 ∧
      (∑ p : Port, (productsForColumn p - 1)) = 3 ∧ Fintype.card Port = 6 := by
  decide +kernel

theorem cancellation_fields_fit :
    (∀ i j, BoundaryWitnessBudget.RationalFieldFits (rootRecord.defect i j)) ∧
    (∀ i j, BoundaryWitnessBudget.RationalFieldFits (rootRecord.target i j)) ∧
    (∀ i j, BoundaryWitnessBudget.RationalFieldFits (rootRecord.factor i j)) ∧
    BoundaryWitnessBudget.RationalFieldFits (1 / 1000) := by
  unfold BoundaryWitnessBudget.RationalFieldFits
  decide +kernel

/-- The full original squared norm numerator fits when residual words share a positive scale. -/
theorem original_residual_word_energy {n : ℕ} (count : 6 * n < 2 ^ 32)
    (words : Coord n → ℤ) (fits : ∀ i, -(2 : ℤ) ^ 31 ≤ words i ∧ words i < 2 ^ 31) :
    (∑ i, (words i) ^ 2) < (2 : ℤ) ^ 94 := by
  have square (i : Coord n) : (words i) ^ 2 ≤ (2 : ℤ) ^ 62 := by
    have bounded := abs_le.mpr ⟨(fits i).1, (fits i).2.le⟩
    have le := (sq_le_sq₀ (abs_nonneg (words i)) (show (0 : ℤ) ≤ 2 ^ 31 by positivity)).mpr bounded
    simpa only [sq_abs, ← pow_mul] using le
  have ports : Fintype.card Port = 6 := by decide
  have count' : 6 * (n : ℤ) < (2 : ℤ) ^ 32 := by exact_mod_cast count
  calc
    _ ≤ ∑ _ : Coord n, (2 : ℤ) ^ 62 := Finset.sum_le_sum fun i _ => square i
    _ = (6 * (n : ℤ)) * (2 : ℤ) ^ 62 := by simp [Fintype.card_prod, ports, mul_comm]
    _ < (2 : ℤ) ^ 32 * 2 ^ 62 := mul_lt_mul_of_pos_right count' (by positivity)
    _ = _ := by norm_num

theorem quotient_profile :
    (1 / 1000 : ℚ) < 4 * (7 / 8 : ℚ) ^ 62 ∧ 4 * (7 / 8 : ℚ) ^ 63 ≤ 1 / 1000 ∧
      Nat.size (2 * 16 ^ 62) = 250 ∧ 315 * (8 + 32 + 32) = (22680 : ℕ) := by
  decide +kernel

end Max.ExteriorTargetReplay

/-- info: 'Max.ExteriorTargetReplay.root_replay_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetReplay.root_replay_sound

/-- info: 'Max.ExteriorTargetReplay.packet_profile' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ExteriorTargetReplay.packet_profile
