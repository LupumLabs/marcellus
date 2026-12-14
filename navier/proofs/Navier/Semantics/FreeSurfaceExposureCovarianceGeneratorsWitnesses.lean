import Navier.Semantics.FreeSurfaceExposureCovarianceGeneratorWords

/-! Controls for generator evidence. The point box
`[[1, 1, 0], [1, 1, 1], [0, 1, 1]]` with zero linear and constant terms passes every test, as a
real box and as integer words, and holds no Gram matrix: the contract of rejection is one way. The
asymmetric point datum `[[1/10, 0], [1, 1]]` shows that `lower_of_box` needs a symmetric datum. -/

namespace Navier.Semantics.FreeSurfaceExposureCovariance

open Set Matrix
open scoped BigOperators InnerProductSpace

set_option autoImplicit false

noncomputable section

/-! ### The converse of rejection fails: an honest one-way contract -/

def pwQ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 1; 0, 1, 1]

def pwBox : GeneratorBox (Fin 3) := ⟨pwQ, pwQ, 0, 0, 0, 0⟩

def pwLower : GeneratorSide (Fin 3) := ⟨1, -1, fun _ => 1, 0⟩

def pwUpper : GeneratorSide (Fin 3) := ⟨3, 3, fun _ => 1, 0⟩

/-- Helper. -/
theorem pwQ_gramLike : GramLike pwQ := by
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> simp [pwQ]
  · fin_cases i <;> fin_cases j <;> simp [pwQ]

/-- Words that pass every test need not admit a source: the Gram words `pwQ` are symmetric with
nonnegative diagonal and every `2 × 2` minor nonnegative (`pwQ_gramLike`), both sides pass with
`C = 0`, and the decision accepts at `eps = 3`; yet `pwQ` is no Gram matrix, its form at
`(1, -1, 1)` being `-1`. With `eps ≥ 0` and checked sides, rejection implies no source
(`generatorDecision_rejected_fields`); non-rejection gives only a symmetric datum. Kills a two-way
reading of `Inconsistent`: the implication from "no realizable source" to rejection, which is the
converse of `generatorDecision_rejected_fields`. It does not refute the converse of
`generatorDecision_rejected`, whose premise is that the box holds no Gram-like datum: this box
holds `pwQ`, which is Gram-like. -/
theorem passing_words_without_source :
    generatorDecision pwBox pwLower pwUpper 3 = .accept ∧
      ∑ i, ∑ j, (![1, -1, 1] : Fin 3 → ℝ) i * (![1, -1, 1] : Fin 3 → ℝ) j * pwQ i j = -1 ∧
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : Fin 3 → F),
        generatorGram φ ≠ pwQ := by
  have hbox : pwBox.Encloses pwQ 0 0 :=
    ⟨fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩
  have hne : ¬ pwBox.Empty := GeneratorBox.not_empty_of_datum pwQ_gramLike.1 hbox
  have hin : ¬ pwBox.Inconsistent := GeneratorBox.not_inconsistent_of_gramLike pwQ_gramLike hbox
  have hl : LowerChecks pwBox pwLower := by
    refine ⟨by norm_num [pwLower], fun _ => one_pos, fun i => ?_⟩
    rcases i with _ | i
    · simp [pwBox, pwLower, GeneratorBox.lowerLo, GeneratorBox.lowerHi, augLower,
        Fintype.sum_option]
    · fin_cases i <;> simp [pwBox, pwLower, GeneratorBox.lowerLo, GeneratorBox.lowerHi, augLower,
        Fintype.sum_option, Fin.sum_univ_three, pwQ]
  have hu : UpperChecks pwBox pwUpper := by
    refine ⟨by norm_num [pwUpper], fun _ => one_pos, fun i => ?_⟩
    rcases i with _ | i
    · simp [pwBox, pwUpper, GeneratorBox.upperLo, GeneratorBox.upperHi, augUpper,
        Fintype.sum_option]
    · fin_cases i <;> simp [pwBox, pwUpper, GeneratorBox.upperLo, GeneratorBox.upperHi, augUpper,
        Fintype.sum_option, Fin.sum_univ_three, pwQ, diagonal_apply] <;> norm_num
  refine ⟨?_, ?_, fun φ hG => ?_⟩
  · unfold generatorDecision
    rw [if_neg (by push Not; exact ⟨hne, hin, hl, hu⟩)]
    exact verdict_accept_iff.mpr ⟨⟨by norm_num [pwLower, pwUpper], by norm_num⟩,
      by norm_num [pwLower], by norm_num [pwUpper]⟩
  · simp [Fin.sum_univ_three, pwQ]
  · have e : ∀ i j, ⟪φ i, φ j⟫_ℝ = pwQ i j := fun i j => by
      rw [← hG]
      rfl
    have h := real_inner_self_nonneg (x := φ 0 - φ 1 + φ 2)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, e] at h
    simp [pwQ] at h
    linarith

/-! ### The same on integer words -/

/-- The Gram words of `pwQ` at `q = 0`, with zero linear and constant words. -/
def pwWords : GeneratorWords (Fin 3) :=
  ⟨!![1, 1, 0; 1, 1, 1; 0, 1, 1], !![1, 1, 0; 1, 1, 1; 0, 1, 1], 0, 0, 0, 0⟩

/-- The lower side words of `pwLower`: multiplier `1`, endpoint `-1`, unit weights, zero factor. -/
def pwLowerWords : SideWords (Fin 3) := ⟨1, -1, fun _ => 1, 0⟩

/-- The upper side words of `pwUpper`: multiplier `3`, endpoint `3`, unit weights, zero factor. -/
def pwUpperWords : SideWords (Fin 3) := ⟨3, 3, fun _ => 1, 0⟩

/-- At `q = r = 0` the words mean the real fixture: `pwWords` the point box `pwBox`, the side
words `pwLower` and `pwUpper`. -/
theorem pwWords_meaning :
    pwWords.meaning 0 = pwBox ∧ pwLowerWords.meaning 0 0 = pwLower ∧
      pwUpperWords.meaning 0 0 = pwUpper := by
  have hQ : scaled 0 !![(1 : ℤ), 1, 0; 1, 1, 1; 0, 1, 1] = pwQ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaled, pwQ]
  have hC : scaled 0 (0 : Matrix (Option (Fin 3)) (Option (Fin 3)) ℤ) = 0 := by
    ext a b
    simp [scaled]
  refine ⟨?_, ?_, ?_⟩
  · simp only [GeneratorWords.meaning, pwWords, pwBox, hQ, GeneratorBox.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩ <;> first | (funext i; simp) | simp
  · simp only [SideWords.meaning, pwLowerWords, pwLower, hC, GeneratorSide.mk.injEq, and_true]
    norm_num
  · simp only [SideWords.meaning, pwUpperWords, pwUpper, hC, GeneratorSide.mk.injEq, and_true]
    norm_num

/-- Integer words that pass every guard need not admit a source. At `q = r = 0` the Gram words
`[[1, 1, 0], [1, 1, 1], [0, 1, 1]]` (`pwWords`, a point box), with zero linear and constant words,
and the side words with unit weights and zero factor, lower multiplier `1` with endpoint `-1` and
upper multiplier `3` with endpoint `3`, pass every guard of `generatorWordsDecision`, which accepts
at `eps = 3`. The form of the Gram words at `(1, -1, 1)` is `-1`, so for no real inner product
space and no `φ` does the meaning of the words enclose the Gram matrix of `φ`, whatever the linear
and constant terms. Kills a two-way reading of rejection, "not rejected implies a source exists",
the converse of `generatorWordsDecision_rejected_fields`. The soundness theorems
(`generatorWordsDecision_accept_sound`, `generatorWordsDecision_violation_sound`) stay conditional
on a source enclosed by the meaning, and this accepted input has none. -/
theorem passing_integer_words_without_source :
    generatorWordsDecision 0 0 pwWords pwLowerWords pwUpperWords 3 = .accept ∧
      pwWords.gramHi = pwWords.gramLo ∧
      ∑ i, ∑ j, (![1, -1, 1] : Fin 3 → ℤ) i * (![1, -1, 1] : Fin 3 → ℤ) j * pwWords.gramLo i j =
        -1 ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (φ : Fin 3 → F)
        (g : Fin 3 → ℝ) (c0 : ℝ), ¬ (pwWords.meaning 0).Encloses (generatorGram φ) g c0 := by
  have hp : Precision 0 0 := by unfold Precision; norm_num
  have hW : pwWords.Admitted := by
    unfold GeneratorWords.Admitted
    decide
  have hlA : pwLowerWords.Admitted := by
    unfold SideWords.Admitted
    decide
  have huA : pwUpperWords.Admitted := by
    unfold SideWords.Admitted
    decide
  have hne : ¬ pwWords.Empty := by
    unfold GeneratorWords.Empty
    decide
  have hin : ¬ pwWords.Inconsistent := by
    unfold GeneratorWords.Inconsistent intSquareLower
    decide
  have hl : IntLowerChecks 0 0 pwWords pwLowerWords := by
    unfold IntLowerChecks IntBoxDominant
    decide
  have hu : IntUpperChecks 0 0 pwWords pwUpperWords := by
    unfold IntUpperChecks IntBoxDominant
    decide
  refine ⟨?_, rfl, by decide, fun φ g c0 hbox => ?_⟩
  · unfold generatorWordsDecision
    rw [if_neg (by push Not; exact ⟨hp, by simp, hW, hlA, huA, hne, hin, hl, hu⟩)]
    exact verdict_accept_iff.mpr ⟨⟨by norm_num [pwLowerWords, pwUpperWords], by norm_num⟩,
      by norm_num [pwLowerWords], by norm_num [pwUpperWords]⟩
  · rw [pwWords_meaning.1] at hbox
    have e : ∀ i j, ⟪φ i, φ j⟫_ℝ = pwQ i j := fun i j =>
      le_antisymm (hbox.1 i j).2 (hbox.1 i j).1
    have h := real_inner_self_nonneg (x := φ 0 - φ 1 + φ 2)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, e] at h
    simp [pwQ] at h
    linarith

/-! ### The symmetry premise of `lower_of_box` -/

def asymLowQ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 10, 0; 1, 1]

def asymLowBox : GeneratorBox (Fin 2) := ⟨asymLowQ, asymLowQ, 0, 0, 0, 0⟩

/-- The symmetry premise of `lower_of_box` is needed: the asymmetric point datum
`[[1/10, 0], [1, 1]]` passes the lower side `λ = 0`, `L = 0`, `C = 0` row by row, yet at
`z = (1/2, -1/4)` in the unit ball `q(z) = -3/80 < L`. Kills dropping `Qᵀ = Q` from
`lower_of_box`. -/
theorem lower_of_box_needs_symm :
    LowerChecks asymLowBox ⟨0, 0, fun _ => 1, 0⟩ ∧ asymLowBox.Encloses asymLowQ 0 0 ∧
      ∑ i, (![1 / 2, -1 / 4] : Fin 2 → ℝ) i ^ 2 ≤ 1 ∧
      genQuad asymLowQ 0 0 ![1 / 2, -1 / 4] = -3 / 80 := by
  refine ⟨⟨le_rfl, fun _ => one_pos, fun i => ?_⟩,
    ⟨fun _ _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩, ?_, ?_⟩
  · rcases i with _ | i
    · simp [asymLowBox, GeneratorBox.lowerLo, GeneratorBox.lowerHi, augLower, Fintype.sum_option]
    · fin_cases i <;> simp [asymLowBox, GeneratorBox.lowerLo, GeneratorBox.lowerHi, augLower,
        Fintype.sum_option, Fin.sum_univ_two, asymLowQ]
  · simp [Fin.sum_univ_two]
    norm_num
  · simp [genQuad, Fin.sum_univ_two, asymLowQ]
    norm_num

end
end Navier.Semantics.FreeSurfaceExposureCovariance

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.pwQ_gramLike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.pwQ_gramLike

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.passing_words_without_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.passing_words_without_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.pwWords_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.pwWords_meaning

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.passing_integer_words_without_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.passing_integer_words_without_source

/-- info: 'Navier.Semantics.FreeSurfaceExposureCovariance.lower_of_box_needs_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceExposureCovariance.lower_of_box_needs_symm
