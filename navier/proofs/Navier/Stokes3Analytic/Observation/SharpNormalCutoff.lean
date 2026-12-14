import Navier.Stokes3Analytic.Observation.Lattice
import Navier.Stokes3Analytic.EnergyBasis

/-! Exact finite near-input traversal for the physical frequency cutoff. -/

namespace Navier.Stokes3Analytic.Observation.SharpNormal

open EnergyBasis

set_option autoImplicit false

private def side (N : ℕ) : List ℤ :=
  (List.range (2 * N + 1)).map fun (i : ℕ) => (i : ℤ) - (N : ℤ)

private theorem mem_side {N : ℕ} {x : ℤ} : x ∈ side N ↔ |x| ≤ (N : ℤ) := by
  simp only [side, List.mem_map, List.mem_range, abs_le]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨lo, hi⟩
    refine ⟨(x + N).toNat, ?_, ?_⟩ <;> omega

private def modeOfTriple (t : ℤ × ℤ × ℤ) : Mode := ![t.1, t.2.1, t.2.2]

private theorem modeOfTriple_injective : Function.Injective modeOfTriple := by
  rintro ⟨x, y, z⟩ ⟨a, b, c⟩ equal
  exact Prod.ext (congrFun equal 0) (Prod.ext (congrFun equal 1) (congrFun equal 2))

/-- Complete closed coordinate box, in ascending X then Y then Z loop order. -/
def coordinateBox (N : Fin 3 → ℕ) : List Mode :=
  ((side (N 0)).product ((side (N 1)).product (side (N 2)))).map modeOfTriple

theorem coordinateBox_nodup (N : Fin 3 → ℕ) : (coordinateBox N).Nodup := by
  have axis (n : ℕ) : (side n).Nodup := List.nodup_range.map fun a b equal => by omega
  exact ((axis (N 0)).product ((axis (N 1)).product (axis (N 2)))).map modeOfTriple_injective

theorem mem_coordinateBox {N : Fin 3 → ℕ} {l : Mode} :
    l ∈ coordinateBox N ↔ InBox N l := by
  unfold coordinateBox
  constructor
  · intro member
    obtain ⟨⟨x, y, z⟩, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨hx, hyz⟩ := List.mem_product.mp inside
    obtain ⟨hy, hz⟩ := List.mem_product.mp hyz
    intro a
    fin_cases a
    · exact mem_side.mp hx
    · exact mem_side.mp hy
    · exact mem_side.mp hz
  · intro inside
    refine List.mem_map.mpr ⟨(l 0, l 1, l 2), List.mem_product.mpr ⟨mem_side.mpr (inside 0),
      List.mem_product.mpr ⟨mem_side.mpr (inside 1), mem_side.mpr (inside 2)⟩⟩, ?_⟩
    funext a
    fin_cases a <;> rfl

/-- Three divisibility tests of the actual determinant-seven adjugate. -/
def adjTest (l : Mode) : Prop :=
  (-l 0 + 5 * l 1 + 3 * l 2) % 7 = 0 ∧ (2 * l 0 - 3 * l 1 + l 2) % 7 = 0 ∧
    (3 * l 0 - l 1 - 2 * l 2) % 7 = 0

instance (l : Mode) : Decidable (adjTest l) := by unfold adjTest; infer_instance

theorem adjTest_iff {l : Mode} : adjTest l ↔ l ∈ Lattice.fixtureLattice := by
  rw [mem_fixtureLattice]
  unfold adjTest
  omega

def fixtureBox : Fin 3 → ℕ := ![6, 9, 15]

/-- The square of the integer wave with components \((15l_0,10l_1,6l_2)\). -/
def fixtureWaveSq (l : Mode) : ℤ := (15 * l 0) ^ 2 + (10 * l 1) ^ 2 + (6 * l 2) ^ 2

theorem fixtureWaveSq_eq (l : Mode) : fixtureWaveSq l = normSq (wave fixtureScale l) := by
  simp [fixtureWaveSq, normSq, dotZ, wave, fixtureScale, Fin.sum_univ_three, pow_two]

def piScale : ℤ := 100000
def piLower : ℤ := 314159
def piUpper : ℤ := 314160

/-- The scale is `D=15` and the physical cutoff is `F=20`. -/
def cutoffSq : ℤ := (300 * piScale) ^ 2

theorem pi_words_bracket :
    (piLower : ℝ) / (piScale : ℝ) ≤ Real.pi ∧ Real.pi ≤ (piUpper : ℝ) / (piScale : ℝ) := by
  constructor
  · norm_num [piLower, piScale]
    linarith only [Real.pi_gt_d6]
  · norm_num [piUpper, piScale]
    linarith only [Real.pi_lt_d6]

/-- The upper admission and lower rejection tests agree on this integer square lattice.
Their inclusive side is unchanged at the cutoff. -/
theorem word_cuts_agree (q : ℤ) :
    (piUpper ^ 2 * q ≤ cutoffSq ↔ q ≤ 9118) ∧ (piLower ^ 2 * q ≤ cutoffSq ↔ q ≤ 9118) := by
  norm_num [piUpper, piLower, cutoffSq, piScale]
  constructor <;> omega

/-- The exact physical classification under the original integer scale and outward pi words. -/
theorem near_iff_square_of_bracket {L : Lengths} (scaled : Scaled L 15 fixtureScale)
    (lower : (piLower : ℝ) / (piScale : ℝ) ≤ Real.pi)
    (upper : Real.pi ≤ (piUpper : ℝ) / (piScale : ℝ)) (l : Mode) :
    ‖kappa L l‖ ≤ 20 ↔ fixtureWaveSq l ≤ 9118 := by
  have lower_sq := pow_le_pow_left₀ (show (0 : ℝ) ≤ (piLower : ℝ) / (piScale : ℝ) by
    norm_num [piLower, piScale]) lower 2
  have upper_sq := pow_le_pow_left₀ Real.pi_pos.le upper 2
  have at_most : (9118 : ℝ) * Real.pi ^ 2 ≤ (15 * (20 : ℝ)) ^ 2 := by
    calc
      _ ≤ 9118 * ((piUpper : ℝ) / (piScale : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left upper_sq (by norm_num)
      _ ≤ _ := by norm_num [piUpper, piScale]
  have strictly_above : (15 * (20 : ℝ)) ^ 2 < ((9118 : ℤ) + 1 : ℝ) * Real.pi ^ 2 := by
    calc
      _ < ((9118 : ℤ) + 1 : ℝ) * ((piLower : ℝ) / (piScale : ℝ)) ^ 2 :=
        by norm_num [piLower, piScale]
      _ ≤ _ := mul_le_mul_of_nonneg_left lower_sq (by norm_num)
  rw [fixtureWaveSq_eq]
  constructor
  · intro near
    by_contra! far
    exact (not_lt_of_ge near) (lt_of_lt_normSq scaled strictly_above far)
  · intro near
    exact le_of_normSq_le scaled (by norm_num) at_most near

/-- Outside one of the closed coordinate ranges the true wave norm is strictly beyond 20. -/
theorem far_of_not_fixtureBox {l : Mode} (outside : ¬ InBox fixtureBox l) :
    20 < ‖kappa Lattice.fixtureLengths l‖ := by
  refine cutoff_lt_of_not_inBox (N := fixtureBox) (L := Lattice.fixtureLengths) ?_ outside
  intro a
  fin_cases a <;> norm_num [fixtureBox, Lattice.fixtureLengths]

/-- The bounded box keeps the squared integer wave between zero and 24300. -/
theorem fixtureWaveSq_bound {l : Mode} (inside : InBox fixtureBox l) :
    0 ≤ fixtureWaveSq l ∧ fixtureWaveSq l ≤ 24300 := by
  have x := abs_le.mp (inside 0)
  have y := abs_le.mp (inside 1)
  have z := abs_le.mp (inside 2)
  change -6 ≤ l 0 ∧ l 0 ≤ 6 at x
  change -9 ≤ l 1 ∧ l 1 ≤ 9 at y
  change -15 ≤ l 2 ∧ l 2 ≤ 15 at z
  have bx : (15 * l 0) ^ 2 ≤ 8100 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ l 0 + 6) (by omega : 0 ≤ 6 - l 0)]
  have by₁ : (10 * l 1) ^ 2 ≤ 8100 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ l 1 + 9) (by omega : 0 ≤ 9 - l 1)]
  have bz : (6 * l 2) ^ 2 ≤ 8100 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ l 2 + 15) (by omega : 0 ≤ 15 - l 2)]
  unfold fixtureWaveSq
  exact ⟨by positivity, by omega⟩

/-- Both directed squared frequency products fit unsigned 52 bits on the traversal box. -/
theorem squared_check_fits {l : Mode} (inside : InBox fixtureBox l) {p : ℤ}
    (lower : piLower ≤ p) (upper : p ≤ piUpper) : 0 ≤ p ^ 2 * fixtureWaveSq l ∧
      p ^ 2 * fixtureWaveSq l < 2 ^ 52 := by
  obtain ⟨nonneg, size⟩ := fixtureWaveSq_bound inside
  have p_nonneg : 0 ≤ p := (by norm_num [piLower] : (0 : ℤ) ≤ piLower).trans lower
  refine ⟨mul_nonneg (sq_nonneg _) nonneg, ?_⟩
  calc
    _ ≤ piUpper ^ 2 * 24300 :=
      mul_le_mul (pow_le_pow_left₀ p_nonneg upper 2) size nonneg (sq_nonneg _)
    _ < _ := by norm_num [piUpper]

/-- The finite filter retains all inputs whose lower frequency test permits the cutoff. -/
def acceptsInput (piWord : ℤ) (l : Mode) : Bool :=
  decide (l ≠ 0 ∧ adjTest l ∧ piWord ^ 2 * fixtureWaveSq l ≤ cutoffSq)

/-- Lower screening retains equality and any potential straddler. -/
def candidateInputs : List Mode := (coordinateBox fixtureBox).filter (acceptsInput piLower)

/-- With the fixture words there are no straddlers. The same list is obtained by upper screening. -/
theorem candidateInputs_eq_replay :
    candidateInputs = (coordinateBox fixtureBox).filter (acceptsInput piUpper) := by
  apply List.filter_congr
  intro j _
  unfold acceptsInput
  rw [decide_eq_decide,
    (word_cuts_agree (fixtureWaveSq j)).1, (word_cuts_agree (fixtureWaveSq j)).2]

/-- Every nonzero near point of the actual velocity lattice occurs once in the traversal. -/
theorem mem_candidateInputs {l : Mode} :
    l ∈ candidateInputs ↔
      l ∈ Lattice.fixtureLattice ∧ l ≠ 0 ∧ ‖kappa Lattice.fixtureLengths l‖ ≤ 20 := by
  have check := near_iff_square_of_bracket fixture_scaled pi_words_bracket.1 pi_words_bracket.2 l
  simp only [candidateInputs, List.mem_filter, mem_coordinateBox, acceptsInput, decide_eq_true_eq,
    adjTest_iff, (word_cuts_agree (fixtureWaveSq l)).2, ← check]
  constructor
  · rintro ⟨_, nonzero, member, near⟩
    exact ⟨member, nonzero, near⟩
  · rintro ⟨member, nonzero, near⟩
    have box : InBox fixtureBox l := by
      by_contra outside
      exact (not_lt_of_ge near) (far_of_not_fixtureBox outside)
    exact ⟨box, nonzero, member, near⟩

theorem candidateInputs_nodup : candidateInputs.Nodup :=
  (coordinateBox_nodup fixtureBox).filter _

/-- A lower check that rejects an input certifies strict separation even off the lattice. -/
theorem far_of_word_reject {l : Mode} (reject : cutoffSq < piLower ^ 2 * fixtureWaveSq l) :
    20 < ‖kappa Lattice.fixtureLengths l‖ := by
  rw [← not_le]
  intro near
  have check := near_iff_square_of_bracket fixture_scaled pi_words_bracket.1 pi_words_bracket.2 l
  exact (not_le_of_gt reject) ((word_cuts_agree (fixtureWaveSq l)).2.mpr (check.mp near))

/-- The analytic far row covers every omitted, admitted nonzero lattice input. -/
theorem far_of_not_mem_candidateInputs {l : Mode} (member : l ∈ Lattice.fixtureLattice)
    (nonzero : l ≠ 0) (omitted : l ∉ candidateInputs) : 20 < ‖kappa Lattice.fixtureLengths l‖ := by
  exact lt_of_not_ge fun near => omitted (mem_candidateInputs.mpr ⟨member, nonzero, near⟩)

end Navier.Stokes3Analytic.Observation.SharpNormal

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.coordinateBox_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.coordinateBox_nodup

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.adjTest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.adjTest_iff

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.pi_words_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.pi_words_bracket

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.word_cuts_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.word_cuts_agree

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.near_iff_square_of_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.near_iff_square_of_bracket

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.far_of_not_fixtureBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.far_of_not_fixtureBox

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.squared_check_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.squared_check_fits

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.candidateInputs_eq_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.candidateInputs_eq_replay

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.mem_candidateInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.mem_candidateInputs

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.candidateInputs_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.candidateInputs_nodup

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.far_of_word_reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.far_of_word_reject

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.far_of_not_mem_candidateInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.far_of_not_mem_candidateInputs
