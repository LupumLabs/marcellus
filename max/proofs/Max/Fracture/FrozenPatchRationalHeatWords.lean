import Max.Fracture.FrozenPatchRationalHeatWitness

/-! # Division-free integer replay of a rational heat witness

All drives share a positive denominator, and all weights share another.
Cross-multiplied moment equations give a checker over mathematical integers
for a fixed number of rows.
-/

namespace Max.FrozenPatchRationalHeatWords

open scoped BigOperators
set_option autoImplicit false

abbrev Denominator := {d : ℤ // 0 < d}

structure AtomNumerators where
  drive : ℤ
  weight : ℤ

def moment {n : ℕ} (rows : Fin n → AtomNumerators) (k : ℕ) : ℤ :=
  ∑ i, (rows i).weight * (rows i).drive ^ k

/-- Integer guards and scaled equalities for the capture and target heat. -/
def Fits {n : ℕ} (D W : Denominator) (rows : Fin n → AtomNumerators)
    (a : ℤ) (b : Denominator) : Prop :=
  StrictMono (fun i => (rows i).drive) ∧
  (∀ i, -(D : ℤ) ≤ (rows i).drive ∧ (rows i).drive ≤ (D : ℤ) ∧ 0 < (rows i).weight) ∧
  moment rows 0 = 8 * (W : ℤ) ∧
  moment rows 1 = 5 * (W : ℤ) * (D : ℤ) ∧
  8 * moment rows 2 = 29 * (W : ℤ) * (D : ℤ) ^ 2 ∧
  4 * (b : ℤ) * moment rows 4 = (29 * (b : ℤ) - 8 * a) * (W : ℤ) * (D : ℤ) ^ 4

instance {n : ℕ} (D W : Denominator) (rows : Fin n → AtomNumerators)
    (a : ℤ) (b : Denominator) : Decidable (Fits D W rows a b) := by
  letI : Decidable (StrictMono (fun i => (rows i).drive)) := by
    cases n with
    | zero => exact isTrue fun {i} _ => Fin.elim0 i
    | succ n => exact decidable_of_iff _ Fin.strictMono_iff_lt_succ.symm
  unfold Fits
  infer_instance

/-- Replay using integer arithmetic and comparisons. -/
def check {n : ℕ} (D W : Denominator) (rows : Fin n → AtomNumerators)
    (a : ℤ) (b : Denominator) : Bool := decide (Fits D W rows a b)

def decodeAtoms {n : ℕ} (D W : Denominator) (rows : Fin n → AtomNumerators) :
    Fin n → FrozenPatchRationalHeatWitness.Atom :=
  fun i => ⟨((rows i).drive : ℚ) / (D : ℤ), ((rows i).weight : ℚ) / (W : ℤ)⟩

def decodeHeat (a : ℤ) (b : Denominator) : ℚ := (a : ℚ) / (b : ℤ)

private theorem denominator_pos (D : Denominator) : 0 < ((D : ℤ) : ℚ) := by
  exact_mod_cast D.property

theorem decoded_moment {n : ℕ} (D W : Denominator) (rows : Fin n → AtomNumerators) (k : ℕ) :
    FrozenPatchRationalHeatWitness.moment (decodeAtoms D W rows) k =
      (moment rows k : ℚ) / ((W : ℤ) * ((D : ℤ) : ℚ) ^ k) := by
  simp only [FrozenPatchReachableSummary.moment, moment, decodeAtoms, div_pow, div_mul_div_comm,
    Int.cast_sum, Int.cast_mul, Int.cast_pow, Finset.sum_div]

private theorem decoded_moment_eq_div_iff {n : ℕ} (D W : Denominator)
    (rows : Fin n → AtomNumerators) (k : ℕ) {a b : ℤ} (hb : 0 < b) :
    FrozenPatchRationalHeatWitness.moment (decodeAtoms D W rows) k = (a : ℚ) / b ↔
      b * moment rows k = a * (W : ℤ) * (D : ℤ) ^ k := by
  have hden : 0 < ((W : ℤ) : ℚ) * ((D : ℤ) : ℚ) ^ k :=
    mul_pos (denominator_pos W) (pow_pos (denominator_pos D) k)
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [decoded_moment, div_eq_div_iff hden.ne' hb'.ne', mul_comm (moment rows k : ℚ),
    ← mul_assoc (a : ℚ)]
  norm_cast

/-- The integer conditions hold exactly when the decoded rational rows fit. -/
theorem fits_iff {n : ℕ} (D W : Denominator) (rows : Fin n → AtomNumerators)
    (a : ℤ) (b : Denominator) :
    Fits D W rows a b ↔ FrozenPatchRationalHeatWitness.Fits (decodeAtoms D W rows) (decodeHeat a b) := by
  have order : StrictMono (fun i => (decodeAtoms D W rows i).drive) ↔
      StrictMono (fun i => (rows i).drive) := by
    simp only [StrictMono, decodeAtoms, div_lt_div_iff_of_pos_right (denominator_pos D), Int.cast_lt]
  have guards :
      (∀ i, -1 ≤ (decodeAtoms D W rows i).drive ∧ (decodeAtoms D W rows i).drive ≤ 1 ∧
        0 < (decodeAtoms D W rows i).weight) ↔
      (∀ i, -(D : ℤ) ≤ (rows i).drive ∧ (rows i).drive ≤ (D : ℤ) ∧ 0 < (rows i).weight) := by
    simp only [decodeAtoms, le_div_iff₀ (denominator_pos D), div_le_iff₀ (denominator_pos D),
      div_pos_iff_of_pos_right (denominator_pos W), neg_mul, one_mul, ← Int.cast_neg,
      Int.cast_le, Int.cast_pos]
  have mass : FrozenPatchRationalHeatWitness.moment (decodeAtoms D W rows) 0 = 8 ↔
      moment rows 0 = 8 * (W : ℤ) := by
    simpa using decoded_moment_eq_div_iff D W rows 0 (a := 8) (b := 1) (by decide)
  have first : FrozenPatchRationalHeatWitness.moment (decodeAtoms D W rows) 1 = 5 ↔
      moment rows 1 = 5 * (W : ℤ) * (D : ℤ) := by
    simpa using decoded_moment_eq_div_iff D W rows 1 (a := 5) (b := 1) (by decide)
  have second : FrozenPatchRationalHeatWitness.moment (decodeAtoms D W rows) 2 = 29 / 8 ↔
      8 * moment rows 2 = 29 * (W : ℤ) * (D : ℤ) ^ 2 := by
    simpa using decoded_moment_eq_div_iff D W rows 2 (a := 29) (b := 8) (by decide)
  have scaled_target : (29 / 4 : ℚ) - 2 * decodeHeat a b =
      ((29 * (b : ℤ) - 8 * a : ℤ) : ℚ) / ((4 * (b : ℤ) : ℤ) : ℚ) := by
    unfold decodeHeat
    push_cast
    field_simp [(denominator_pos b).ne']
    ring
  have fourth := decoded_moment_eq_div_iff D W rows 4 (a := 29 * (b : ℤ) - 8 * a)
    (b := 4 * (b : ℤ)) (mul_pos (by decide) b.property)
  simp only [Fits, FrozenPatchRationalHeatWitness.Fits, order, guards, mass, first, second,
    scaled_target, fourth]

/-- Acceptance replays the same fixed-count rational witness. -/
theorem check_iff {n : ℕ} (D W : Denominator) (rows : Fin n → AtomNumerators)
    (a : ℤ) (b : Denominator) :
    check D W rows a b = true ↔
      FrozenPatchRationalHeatWitness.Fits (decodeAtoms D W rows) (decodeHeat a b) := by
  rw [check, decide_eq_true_eq, fits_iff]

/-- The three-atom witness for `599/256` with drive denominator `144` and weight denominator `95557`. -/
theorem offAnchor_checked :
    check ⟨144, by decide⟩ ⟨95557, by decide⟩
      (![⟨-99, 2336⟩, ⟨66, 505512⟩, ⟨139, 256608⟩] : Fin 3 → AtomNumerators)
      599 ⟨256, by decide⟩ = true := by decide +kernel

end Max.FrozenPatchRationalHeatWords

/-- info: 'Max.FrozenPatchRationalHeatWords.check_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalHeatWords.check_iff

/-- info: 'Max.FrozenPatchRationalHeatWords.offAnchor_checked' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchRationalHeatWords.offAnchor_checked
