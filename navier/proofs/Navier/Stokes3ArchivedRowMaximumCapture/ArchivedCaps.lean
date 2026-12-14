import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedCapsWords
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedContinuation

/-! Kernel-checked mass and first-moment operands for the two archived slabs. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open EnergyBasis (dotQ normSq dotZ wave fixtureScale norm_vecC fixture_scaled norm_kappa_eq)
open Lattice Supplier FinitePath
open ArchivedCorrection ArchivedContinuation

set_option autoImplicit false

private def q40 (word : ℕ) : ℚ := word / 1099511627776
private def piUpper : ℚ := 314159265358979323847 / 100000000000000000000

private def amplitudeSquare (row : ArchiveRow) (q : Fin 4) : ℚ :=
  dotQ (amplitude row q) (amplitude row q)

private def momentSquare (row : ArchiveRow) (q : Fin 4) : ℚ :=
  (normSq (wave fixtureScale (mode row)) : ℚ) * amplitudeSquare row q

private def bracket (square : ℚ) (word : ℕ) : Bool :=
  decide (square ≤ q40 word ^ 2 ∧ (word = 0 ∨ (q40 word - q40 1) ^ 2 < square))

private def checkedWords (entry : ArchiveRow × NormWords) : Bool :=
  (List.finRange 4).all fun q =>
    bracket (amplitudeSquare entry.1 q) (entry.2.mass q) &&
    bracket (momentSquare entry.1 q) (entry.2.moment q)

private theorem first_brackets : (firstRows.zip firstWords).all checkedWords = true := by
  with_unfolding_all decide

private theorem second_brackets : (secondRows.zip secondWords).all checkedWords = true := by
  with_unfolding_all decide

private theorem q40_encloses {square : ℚ} {word : ℕ} (checked : bracket square word = true) :
    √(square : ℝ) ≤ (q40 word : ℝ) := by
  have value : square ≤ q40 word ^ 2 := (of_decide_eq_true checked).1
  rw [Real.sqrt_le_left (by unfold q40; positivity)]
  exact_mod_cast value

private theorem row_norm (row : ArchiveRow) (q : Fin 4) :
    ‖rowValue row q‖ = √(amplitudeSquare row q : ℝ) := by
  rw [rowValue, norm_smul, norm_mul, norm_neg, Complex.norm_I, Residual.norm_phase,
    mul_one, one_mul, norm_vecC, amplitudeSquare]

private theorem row_moment {row : ArchiveRow} {q : Fin 4} {word : ℕ}
    (checked : bracket (momentSquare row q) word = true) :
    ‖kappa fixtureLengths (mode row)‖ * ‖rowValue row q‖ ≤ (piUpper / 15 * q40 word : ℚ) := by
  have wave_nonneg : 0 ≤ normSq (wave fixtureScale (mode row)) := by
    unfold normSq dotZ
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have wave_real : 0 ≤ (normSq (wave fixtureScale (mode row)) : ℝ) := by exact_mod_cast wave_nonneg
  have bound := q40_encloses checked
  simp only [momentSquare, Rat.cast_mul, Rat.cast_intCast] at bound
  rw [Real.sqrt_mul wave_real] at bound
  have pi_le : Real.pi / (15 : ℕ) ≤ (piUpper / 15 : ℚ) := by
    change Real.pi / (15 : ℝ) ≤ _
    norm_num [piUpper]
    linarith [Real.pi_lt_d20]
  have price_nonneg : 0 ≤ (q40 word : ℝ) := by unfold q40; positivity
  rw [norm_kappa_eq fixture_scaled, row_norm, mul_assoc, Rat.cast_mul]
  exact (mul_le_mul_of_nonneg_left bound (by positivity)).trans
    (mul_le_mul_of_nonneg_right pi_le price_nonneg)

private theorem sum_over_rows {rows : List ArchiveRow}
    (keys : (rows.map ArchiveRow.index).Nodup) (sized : rowCarrier rows ⊆ carrier fixtureK 3)
    (q : Fin 4) (weight : Mode → ℝ) :
    (∑ l ∈ carrier fixtureK 3, weight l * ‖coefficients rows q l‖) =
      ((rows.map fun r => weight (mode r) * ‖rowValue r q‖).sum) := by
  classical
  have narrow : (∑ l ∈ rowCarrier rows, weight l * ‖coefficients rows q l‖) =
      ∑ l ∈ carrier fixtureK 3, weight l * ‖coefficients rows q l‖ :=
    Finset.sum_subset sized fun l _ outside => by rw [coefficients_on_rows rows q l outside, norm_zero, mul_zero]
  rw [← narrow, rowCarrier, Finset.sum_image (fun a ha b hb equal => row_mode_inj keys ha hb equal),
    List.sum_toFinset _ (List.Nodup.of_map ArchiveRow.index keys)]
  congr 1
  apply List.map_congr_left
  intro r member
  rw [at_row keys (List.mem_toFinset.mpr member)]

private theorem sum_pairwise_le {α β : Type} {xs : List α} {ys : List β}
    (length : xs.length = ys.length) {f : α → ℝ} {g : β → ℝ}
    (door : ∀ entry ∈ xs.zip ys, f entry.1 ≤ g entry.2) :
    (xs.map f).sum ≤ (ys.map g).sum := by
  induction xs generalizing ys with
  | nil => have h : ys = [] := List.length_eq_zero_iff.mp length.symm; simp [h]
  | cons x xs step =>
    cases ys with
    | nil => simp at length
    | cons y ys =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (door (x, y) (by simp))
        (step (by simpa using length) (fun entry inside => door entry (by simp [inside])))

private def numerator (words : List NormWords) (field : NormWords → ℕ) : ℕ := (words.map field).sum

private theorem sum_q40 (words : List NormWords) (field : NormWords → ℕ) (factor : ℚ) :
    (words.map fun w => ((factor * q40 (field w) : ℚ) : ℝ)).sum =
      ((factor * q40 (numerator words field) : ℚ) : ℝ) := by
  induction words with
  | nil => simp [numerator, q40]
  | cons r rows step =>
    rw [List.map_cons, List.sum_cons, step]
    simp only [numerator, List.map_cons, List.sum_cons, q40, Rat.cast_mul, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_ofNat, Nat.cast_add, Rat.cast_add]
    ring

private theorem word_sums {rows : List ArchiveRow} {words : List NormWords}
    (keys : (rows.map ArchiveRow.index).Nodup) (sized : rowCarrier rows ⊆ carrier fixtureK 3)
    (length : rows.length = words.length) (checked : (rows.zip words).all checkedWords = true)
    (q : Fin 4) :
    (∑ l ∈ carrier fixtureK 3, ‖coefficients rows q l‖) ≤ (q40 (numerator words (fun w => w.mass q)) : ℝ) ∧
    (∑ l ∈ carrier fixtureK 3, ‖kappa fixtureLengths l‖ * ‖coefficients rows q l‖) ≤
      (piUpper / 15 * q40 (numerator words (fun w => w.moment q)) : ℚ) := by
  have each : ∀ entry ∈ rows.zip words,
      bracket (amplitudeSquare entry.1 q) (entry.2.mass q) = true ∧
      bracket (momentSquare entry.1 q) (entry.2.moment q) = true := by
    intro entry inside
    have all := List.all_eq_true.mp checked entry inside
    exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp all q (List.mem_finRange q))
  constructor
  · have fold := sum_pairwise_le length
      (f := fun r => ‖rowValue r q‖) (g := fun w => ((1 * q40 (w.mass q) : ℚ) : ℝ))
      (fun entry inside => by rw [row_norm]; simpa only [one_mul] using q40_encloses (each entry inside).1)
    rw [sum_q40, one_mul] at fold
    have exactRows := sum_over_rows keys sized q (fun _ => 1)
    simp only [one_mul] at exactRows
    exact exactRows.trans_le fold
  · rw [sum_over_rows keys sized q (fun l => ‖kappa fixtureLengths l‖), ← sum_q40]
    exact sum_pairwise_le length (fun entry inside => row_moment (each entry inside).2)

private theorem first_mass_numerators : ∀ q : Fin 4,
    numerator firstWords (fun w => w.mass q) = firstMassNumerators q := by decide

private theorem first_moment_numerators : ∀ q : Fin 4,
    numerator firstWords (fun w => w.moment q) = firstMomentNumerators q := by decide

private theorem second_mass_numerators : ∀ q : Fin 4,
    numerator secondWords (fun w => w.mass q) = secondMassNumerators q := by decide

private theorem second_moment_numerators : ∀ q : Fin 4,
    numerator secondWords (fun w => w.moment q) = secondMomentNumerators q := by decide

private theorem first_bounds (q : Fin 4) :
    (∑ l ∈ first.carrier, ‖first.coeff q l‖) ≤ first.massCap q ∧
    (∑ l ∈ first.carrier, ‖kappa fixtureLengths l‖ * ‖first.coeff q l‖) ≤ first.momentCap q := by
  have fold := word_sums first_nodup_keys first_carrier_subset (by decide) first_brackets q
  rw [first_mass_numerators q, first_moment_numerators q] at fold
  have mass : (q40 (firstMassNumerators q) : ℝ) ≤ first.massCap q := by
    fin_cases q <;> norm_num [q40, firstMassNumerators, first, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ]
  have moment : ((piUpper / 15 * q40 (firstMomentNumerators q) : ℚ) : ℝ) ≤ first.momentCap q := by
    fin_cases q <;> norm_num [q40, piUpper, firstMomentNumerators, first, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ]
  change (∑ l ∈ carrier fixtureK 3, ‖firstCoefficients q l‖) ≤ first.massCap q ∧
    (∑ l ∈ carrier fixtureK 3, ‖kappa fixtureLengths l‖ * ‖firstCoefficients q l‖) ≤ first.momentCap q
  rw [first_coefficients]
  exact ⟨fold.1.trans mass, fold.2.trans moment⟩

private theorem second_bounds (q : Fin 4) :
    (∑ l ∈ second.carrier, ‖second.coeff q l‖) ≤ second.massCap q ∧
    (∑ l ∈ second.carrier, ‖kappa fixtureLengths l‖ * ‖second.coeff q l‖) ≤ second.momentCap q := by
  have fold := word_sums second_nodup_keys second_carrier_subset (by decide) second_brackets q
  rw [second_mass_numerators q, second_moment_numerators q] at fold
  have mass : (q40 (secondMassNumerators q) : ℝ) ≤ second.massCap q := by
    fin_cases q <;> norm_num [q40, secondMassNumerators, second, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ]
  have moment : ((piUpper / 15 * q40 (secondMomentNumerators q) : ℚ) : ℝ) ≤ second.momentCap q := by
    fin_cases q <;> norm_num [q40, piUpper, secondMomentNumerators, second, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ]
  change (∑ l ∈ carrier fixtureK 3, ‖secondCoefficients q l‖) ≤ second.massCap q ∧
    (∑ l ∈ carrier fixtureK 3, ‖kappa fixtureLengths l‖ * ‖secondCoefficients q l‖) ≤ second.momentCap q
  rw [second_coefficients]
  exact ⟨fold.1.trans mass, fold.2.trans moment⟩

/-- The first cap record requires only the exact complete residual-coefficient bounds. -/
theorem first_caps
    (residual : ∀ q : Fin 7, (∑ l ∈ first.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity first.coeff q l‖) ≤
        first.defectCap q) :
    first.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) :=
  ⟨by norm_num [first], first_finite, first_solenoidal,
    fun q => (first_bounds q).1, fun q => (first_bounds q).2, residual⟩

/-- The second cap record requires only the exact complete residual-coefficient bounds. -/
theorem second_caps
    (residual : ∀ q : Fin 7, (∑ l ∈ second.residualCarrier (carrier fixtureK 1),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity second.coeff q l‖) ≤
        second.defectCap q) :
    second.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1) :=
  ⟨by norm_num [second], second_finite, second_solenoidal,
    fun q => (second_bounds q).1, fun q => (second_bounds q).2, residual⟩

end NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.first_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.first_caps

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.second_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedCaps.second_caps
