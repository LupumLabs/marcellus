import Max.BackwardEuler.TwoBathCovariance
import Max.BackwardEuler.TwoBathCovarianceWords
import Max.BackwardEuler.TwoBathCovarianceReadouts

/-!
# Two-bath receipt correspondence

The wrapper boundary supplies a checked reference, ordered variances, a valid
hot Gram and the checked square response. The fixed dispatch below reproduces
the wrapper's emission rows and the three entries of each exterior form.
-/

namespace Max.TwoBathCovarianceReplay

open Aeneas Aeneas.Std Result
open Matrix
open MaxTwoBathCovarianceSource.two_bath_covariance.kernel
open TwoBathCovariance (Mode Port Block Full ValidGram CovariancePossible GaussianRational)
open TwoBathCovarianceWords (ColumnWords columnValue pair_matches_spec emission_invertible_spec
  check_projector_spec check_square_rational)
open TwoBathCovarianceReadouts (RowWords rowValue hotNumerator totalNumerator coldNumerator
  weightedNumerator projectorNumerators hotNumerator_eq_sum totalNumerator_eq_sum
  read_entry_spec read_scales_spec)
open scoped BigOperators

set_option autoImplicit false

abbrev portSlot : Port ≃ Fin 4 := finSumFinEquiv

structure FrameWords where
  columns : Fin 4 → ColumnWords
  denominator : U32

structure GramWords where
  first : U32
  cross : I32
  second : U32
  denominator : U32

structure VarianceWords where
  cold : U16
  hot : U16
  denominator : U16

def FrameWords.reference (frame : FrameWords) : Full ℚ :=
  Matrix.of fun i j => (columnValue (frame.columns (portSlot j)) (portSlot i) : ℚ) /
    (frame.denominator.val : ℚ)

private def exteriorWord (frame : FrameWords) (i : Mode) (j : Fin 4) : I32 :=
  (frame.columns j).val[i.val]'(by
    rw [(frame.columns j).property]
    have bound := i.isLt
    exact bound.trans (by decide))

/-- Rust reads columns 2 and 3 at exterior row `i`, preserving the signed basis. -/
def FrameWords.emissionRow (frame : FrameWords) (i : Mode) : RowWords :=
  Aeneas.Std.Array.make 2#usize [exteriorWord frame i 2, exteriorWord frame i 3]

def FrameWords.emission (frame : FrameWords) : Block ℚ := toBlocks₁₂ frame.reference

theorem FrameWords.emission_apply (frame : FrameWords) (i j : Mode) :
    frame.emission i j = (rowValue (frame.emissionRow i) j : ℚ) / (frame.denominator.val : ℚ) := by
  fin_cases j <;> rfl

def GramWords.p (g : GramWords) : ℚ := (g.first.val : ℚ) / (g.denominator.val : ℚ)
def GramWords.q (g : GramWords) : ℚ := (g.cross.val : ℚ) / (g.denominator.val : ℚ)
def GramWords.r (g : GramWords) : ℚ := (g.second.val : ℚ) / (g.denominator.val : ℚ)

def GramWords.matrix (g : GramWords) : Block ℚ := TwoBathCovariance.gram g.p g.q g.r

theorem GramWords.projector_matches_iff (g : GramWords) (positive : 0 < g.denominator.val) :
    check_projector g.first g.cross g.second g.denominator = ok true ↔ ValidGram g.p g.q g.r := by
  have nonzero : (g.denominator.val : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  rw [check_projector_spec, Result.ok.injEq, decide_eq_true_eq, ValidGram]
  apply and_congr
  · rw [GramWords.p, GramWords.r, ← add_div, div_eq_iff nonzero, one_mul]
    norm_cast
  · rw [GramWords.p, GramWords.q, GramWords.r, div_mul_div_comm, div_pow, pow_two, pow_two,
      div_left_inj' (mul_ne_zero nonzero nonzero)]
    norm_cast

def VarianceWords.coldValue (v : VarianceWords) : ℚ := (v.cold.val : ℚ) / (v.denominator.val : ℚ)
def VarianceWords.hotValue (v : VarianceWords) : ℚ := (v.hot.val : ℚ) / (v.denominator.val : ℚ)

def FrameWords.coldExterior (frame : FrameWords) (g : GramWords) : Block ℚ :=
  frame.emission * (1 - g.matrix) * frame.emission.transpose

def FrameWords.hotExterior (frame : FrameWords) (g : GramWords) : Block ℚ :=
  frame.emission * g.matrix * frame.emission.transpose

def FrameWords.covariance (frame : FrameWords) (g : GramWords) (v : VarianceWords) : Block ℚ :=
  TwoBathCovariance.emitted frame.emission v.coldValue v.hotValue g.matrix

/-- The checks of the wrapper's admitted branch, with the same columns, rows and scale words. -/
structure AllChecks (frame : FrameWords) (g : GramWords) (v : VarianceWords) (root : U32)
    (answer : Bool) : Prop where
  frame_pos : 0 < frame.denominator.val
  gram_pos : 0 < g.denominator.val
  variance_pos : 0 < v.denominator.val
  variance_order : v.cold.val < v.hot.val
  pairs : ∀ i j : Fin 4, i ≤ j →
    pair_matches (frame.columns i) (frame.columns j) frame.denominator (decide (i = j)) = ok true
  emission : emission_invertible (frame.emissionRow 0) (frame.emissionRow 1) = ok true
  projector : check_projector g.first g.cross g.second g.denominator = ok true
  square : check_square g.first g.denominator root = ok (some answer)

namespace AllChecks

variable {frame : FrameWords} {g : GramWords} {v : VarianceWords} {root : U32} {answer : Bool}

private theorem column_dot (checks : AllChecks frame g v root answer) (i j : Fin 4) :
    (∑ k : Fin 4, columnValue (frame.columns i) k * columnValue (frame.columns j) k) =
      if i = j then (frame.denominator.val : ℤ) * (frame.denominator.val : ℤ) else 0 := by
  have checked (a b : Fin 4) (order : a ≤ b) := checks.pairs a b order
  simp only [pair_matches_spec, Result.ok.injEq, decide_eq_true_eq] at checked
  by_cases forward : i ≤ j
  · exact checked i j forward
  · have reverse := lt_of_not_ge forward
    simpa only [if_neg reverse.ne, if_neg reverse.ne.symm, mul_comm] using checked j i reverse.le

/-- Upper-triangle word checks imply exact orthogonality of the entire registered matrix. -/
theorem reference_orthogonal (checks : AllChecks frame g v root answer) :
    frame.reference.transpose * frame.reference = 1 := by
  apply Matrix.ext
  intro i j
  have nonzero : (frame.denominator.val : ℚ) ≠ 0 := by exact_mod_cast checks.frame_pos.ne'
  have indexed :
      (∑ k : Port, (columnValue (frame.columns (portSlot i)) (portSlot k) : ℚ) *
        (columnValue (frame.columns (portSlot j)) (portSlot k) : ℚ)) =
      ∑ k : Fin 4, (columnValue (frame.columns (portSlot i)) k : ℚ) *
        (columnValue (frame.columns (portSlot j)) k : ℚ) :=
    Equiv.sum_comp portSlot (fun k : Fin 4 => (columnValue (frame.columns (portSlot i)) k : ℚ) *
      (columnValue (frame.columns (portSlot j)) k : ℚ))
  have dots := congrArg (fun z : ℤ => (z : ℚ)) (checks.column_dot (portSlot i) (portSlot j))
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, apply_ite, Int.cast_zero,
    Equiv.apply_eq_iff_eq] at dots
  simp only [Matrix.mul_apply, Matrix.transpose_apply, FrameWords.reference, Matrix.of_apply,
    Matrix.one_apply]
  simp only [div_mul_div_comm]
  rw [← Finset.sum_div, indexed]
  by_cases same : i = j
  · simp only [if_pos same] at dots ⊢
    rw [dots, div_self (mul_ne_zero nonzero nonzero)]
  · simp only [if_neg same] at dots ⊢
    rw [dots, zero_div]

theorem emission_det_ne_zero (checks : AllChecks frame g v root answer) : frame.emission.det ≠ 0 := by
  have run := checks.emission
  simp only [emission_invertible_spec, Result.ok.injEq, decide_eq_true_eq] at run
  have nonzero : (frame.denominator.val : ℚ) ≠ 0 := by exact_mod_cast checks.frame_pos.ne'
  have numerator :
      (rowValue (frame.emissionRow 0) 0 : ℚ) * (rowValue (frame.emissionRow 1) 1 : ℚ) -
      (rowValue (frame.emissionRow 0) 1 : ℚ) * (rowValue (frame.emissionRow 1) 0 : ℚ) ≠ 0 := by
    exact_mod_cast run
  simp only [Matrix.det_fin_two, FrameWords.emission_apply, div_mul_div_comm, ← sub_div]
  exact div_ne_zero numerator (mul_ne_zero nonzero nonzero)

theorem validGram (checks : AllChecks frame g v root answer) : ValidGram g.p g.q g.r :=
  (g.projector_matches_iff checks.gram_pos).mp checks.projector

theorem ordered_variances (checks : AllChecks frame g v root answer) : v.coldValue < v.hotValue := by
  have h : (v.cold.val : ℚ) < (v.hot.val : ℚ) := by exact_mod_cast checks.variance_order
  have positive : (0 : ℚ) < (v.denominator.val : ℚ) := by exact_mod_cast checks.variance_pos
  exact div_lt_div_of_pos_right h positive

theorem rational_completion_iff (checks : AllChecks frame g v root answer) :
    answer = true ↔ CovariancePossible frame.reference v.coldValue v.hotValue (frame.covariance g v) := by
  have square := check_square_rational g.first g.denominator root answer checks.gram_pos.ne' checks.square
  have covariance := TwoBathCovariance.rational_covariance_iff frame.reference checks.reference_orthogonal
    v.coldValue v.hotValue checks.emission_det_ne_zero checks.ordered_variances.ne g.p g.q g.r
  exact square.trans ((and_iff_right checks.validGram).symm.trans covariance.symm)

end AllChecks

section ChangeField

variable {K : Type*} [CommRing K]

private theorem map_weightedGram (f : ℚ →+* K) (a b : ℚ) (P : Block ℚ) :
    f.mapMatrix (TwoBathCovariance.weightedGram a b P) =
      TwoBathCovariance.weightedGram (f a) (f b) (f.mapMatrix P) := by
  ext i j
  by_cases equal : i = j <;>
    simp [RingHom.mapMatrix_apply, TwoBathCovariance.weightedGram, equal]

private theorem map_gram (f : ℚ →+* K) (p q r : ℚ) :
    f.mapMatrix (TwoBathCovariance.gram p q r) = TwoBathCovariance.gram (f p) (f q) (f r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem covariance_map (f : ℚ →+* K) (frame : FrameWords) (g : GramWords) (v : VarianceWords) :
    f.mapMatrix (frame.covariance g v) =
      TwoBathCovariance.emitted (toBlocks₁₂ (f.mapMatrix frame.reference))
        (f v.coldValue) (f v.hotValue) (TwoBathCovariance.gram (f g.p) (f g.q) (f g.r)) := by
  unfold FrameWords.covariance TwoBathCovariance.emitted GramWords.matrix
  rw [map_mul, map_mul, map_weightedGram, map_gram]
  rfl

end ChangeField

private theorem rat_conjTranspose {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℚ) :
    ((Rat.castHom ℂ).mapMatrix M).conjTranspose = ((Rat.castHom ℂ).mapMatrix M).transpose := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]

namespace AllChecks

variable {frame : FrameWords} {g : GramWords} {v : VarianceWords} {root : U32} {answer : Bool}

theorem real_completion (checks : AllChecks frame g v root answer) :
    CovariancePossible ((Rat.castHom ℝ).mapMatrix frame.reference)
      (v.coldValue : ℝ) (v.hotValue : ℝ) ((Rat.castHom ℝ).mapMatrix (frame.covariance g v)) := by
  rw [covariance_map]
  exact TwoBathCovariance.covariance_of_lift _
    (TwoBathCovariance.reference_orthogonal frame.reference checks.reference_orthogonal)
    _ _ _ (TwoBathCovariance.real_of_rational_valid checks.validGram)

theorem gaussian_completion (checks : AllChecks frame g v root answer) :
    ∃ U : Full ℂ,
      U.conjTranspose * U = 1 ∧
      (∀ i j, U i (Sum.inl j) = ((Rat.castHom ℂ).mapMatrix frame.reference) i (Sum.inl j)) ∧
      (∀ i j, GaussianRational (U i j)) ∧
      TwoBathCovariance.complexEmission U (v.coldValue : ℝ) (v.hotValue : ℝ) =
        (Rat.castHom ℂ).mapMatrix (frame.covariance g v) := by
  let U₀ := (Rat.castHom ℂ).mapMatrix frame.reference
  have unitary : U₀.conjTranspose * U₀ = 1 := by
    dsimp only [U₀]
    rw [rat_conjTranspose]
    exact TwoBathCovariance.reference_orthogonal _ checks.reference_orthogonal
  let Q := TwoBathCovariance.gaussianMix g.p g.q g.r
  obtain ⟨rotated, columns, covariance⟩ :=
    TwoBathCovariance.gaussian_completion U₀ unitary (v.coldValue : ℝ) (v.hotValue : ℝ)
      g.p g.q g.r checks.validGram
  have rational (i j : Port) : GaussianRational (U₀ i j) :=
    TwoBathCovariance.gaussian_rat (frame.reference i j)
  have rotationEntries := (TwoBathCovariance.gaussian_lift g.p g.q g.r checks.validGram).2.2.2
  refine ⟨U₀ * fromBlocks (1 : Block ℂ) 0 0 Q, rotated, columns,
    TwoBathCovariance.gaussian_rotated_entries U₀ Q rational rotationEntries, ?_⟩
  have emissionCast : toBlocks₁₂ U₀ = (Rat.castHom ℂ).mapMatrix frame.emission := rfl
  rw [covariance, covariance_map, emissionCast, rat_conjTranspose]
  simp [TwoBathCovariance.emitted]

end AllChecks

def gramScale (frame : FrameWords) (g : GramWords) : ℕ :=
  frame.denominator.val * frame.denominator.val * g.denominator.val

def covarianceScale (frame : FrameWords) (g : GramWords) (v : VarianceWords) : ℕ :=
  gramScale frame g * v.denominator.val

section ScalarReadouts

variable (frame : FrameWords) (g : GramWords) (v : VarianceWords)

private theorem hot_entry (framePos : 0 < frame.denominator.val) (gramPos : 0 < g.denominator.val)
    (i j : Mode) :
    frame.hotExterior g i j =
      (hotNumerator (frame.emissionRow i) (frame.emissionRow j) g.first g.cross g.second : ℚ) /
        (gramScale frame g : ℚ) := by
  have f : (frame.denominator.val : ℚ) ≠ 0 := by exact_mod_cast framePos.ne'
  have p : (g.denominator.val : ℚ) ≠ 0 := by exact_mod_cast gramPos.ne'
  rw [hotNumerator_eq_sum]
  simp [FrameWords.hotExterior, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    FrameWords.emission_apply, GramWords.matrix, TwoBathCovariance.gram, GramWords.p, GramWords.q,
    GramWords.r, projectorNumerators, gramScale]
  field_simp [f, p]
  ring

private theorem total_entry (framePos : 0 < frame.denominator.val) (gramPos : 0 < g.denominator.val)
    (i j : Mode) :
    (frame.emission * frame.emission.transpose) i j =
      (totalNumerator (frame.emissionRow i) (frame.emissionRow j) g.denominator : ℚ) /
        (gramScale frame g : ℚ) := by
  have f : (frame.denominator.val : ℚ) ≠ 0 := by exact_mod_cast framePos.ne'
  have p : (g.denominator.val : ℚ) ≠ 0 := by exact_mod_cast gramPos.ne'
  rw [totalNumerator_eq_sum]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, FrameWords.emission_apply, gramScale]
  field_simp [f, p]

private theorem cold_entry (framePos : 0 < frame.denominator.val) (gramPos : 0 < g.denominator.val)
    (i j : Mode) :
    frame.coldExterior g i j =
      (coldNumerator (frame.emissionRow i) (frame.emissionRow j)
        g.first g.cross g.second g.denominator : ℚ) / (gramScale frame g : ℚ) := by
  unfold FrameWords.coldExterior
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.sub_apply]
  change (frame.emission * frame.emission.transpose) i j - frame.hotExterior g i j = _
  rw [total_entry frame g framePos gramPos, hot_entry frame g framePos gramPos, ← sub_div]
  simp [coldNumerator]

private theorem covariance_as_sum : frame.covariance g v =
    v.coldValue • frame.coldExterior g + v.hotValue • frame.hotExterior g := by
  simp [FrameWords.covariance, TwoBathCovariance.emitted, TwoBathCovariance.weightedGram,
    Matrix.mul_add, Matrix.add_mul, FrameWords.coldExterior, FrameWords.hotExterior]

private theorem covariance_entry (framePos : 0 < frame.denominator.val) (gramPos : 0 < g.denominator.val)
    (variancePos : 0 < v.denominator.val) (i j : Mode) :
    frame.covariance g v i j =
      (weightedNumerator (frame.emissionRow i) (frame.emissionRow j) g.first g.cross g.second
        g.denominator v.cold v.hot : ℚ) / (covarianceScale frame g v : ℚ) := by
  have f : (frame.denominator.val : ℚ) ≠ 0 := by exact_mod_cast framePos.ne'
  have p : (g.denominator.val : ℚ) ≠ 0 := by exact_mod_cast gramPos.ne'
  have w : (v.denominator.val : ℚ) ≠ 0 := by exact_mod_cast variancePos.ne'
  rw [covariance_as_sum, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, cold_entry frame g framePos gramPos, hot_entry frame g framePos gramPos]
  simp [VarianceWords.coldValue, VarianceWords.hotValue, weightedNumerator, covarianceScale, gramScale]
  field_simp [f, p, w]

private theorem gram_transpose : g.matrix.transpose = g.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem hot_transpose : (frame.hotExterior g).transpose = frame.hotExterior g := by
  simp [FrameWords.hotExterior, Matrix.transpose_mul, gram_transpose, Matrix.mul_assoc]

private theorem cold_transpose : (frame.coldExterior g).transpose = frame.coldExterior g := by
  simp [FrameWords.coldExterior, Matrix.transpose_mul, gram_transpose, Matrix.mul_assoc]

private theorem covariance_transpose : (frame.covariance g v).transpose = frame.covariance g v := by
  simp [covariance_as_sum, hot_transpose, cold_transpose]

end ScalarReadouts

structure ExteriorWords where
  numerators : Fin 3 → I128
  denominator : U128

structure ReadoutWords where
  coldExterior : ExteriorWords
  hotExterior : ExteriorWords
  covariance : ExteriorWords

/-- The three slots in Rust exterior order. -/
def exteriorSlots : Fin 3 → Mode × Mode := ![(0, 0), (0, 1), (1, 1)]

def ExteriorWords.value (words : ExteriorWords) (slot : Fin 3) : ℚ :=
  ((words.numerators slot).val : ℚ) / (words.denominator.val : ℚ)

def ExteriorWords.decode (words : ExteriorWords) : Block ℚ :=
  !![words.value 0, words.value 1; words.value 1, words.value 2]

private theorem decode_slots {words : ExteriorWords} {B : Block ℚ} (symm : B.transpose = B)
    (values : ∀ s, words.value s = B (exteriorSlots s).1 (exteriorSlots s).2) : words.decode = B := by
  have reflected : B 0 1 = B 1 0 := congrFun (congrFun symm 1) 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ExteriorWords.decode, values, exteriorSlots, reflected]

/-- The wrapper dispatch runs the three captured entries and uses their shared scales. -/
def replayReadouts (frame : FrameWords) (g : GramWords) (v : VarianceWords) : Result ReadoutWords := do
  let entry := fun i j : Mode => read_entry (frame.emissionRow i) (frame.emissionRow j)
    g.first g.cross g.second g.denominator v.cold v.hot
  let e00 ← entry 0 0
  let e01 ← entry 0 1
  let e11 ← entry 1 1
  let (gram, covariance) ← read_scales frame.denominator g.denominator v.denominator
  ok ⟨⟨![e00.1, e01.1, e11.1], gram⟩,
    ⟨![e00.2.1, e01.2.1, e11.2.1], gram⟩,
    ⟨![e00.2.2, e01.2.2, e11.2.2], covariance⟩⟩

structure ReadoutsExact (frame : FrameWords) (g : GramWords) (v : VarianceWords) (out : ReadoutWords) :
    Prop where
  cold_scale : out.coldExterior.denominator.val = gramScale frame g
  hot_scale : out.hotExterior.denominator.val = gramScale frame g
  covariance_scale : out.covariance.denominator.val = covarianceScale frame g v
  cold_pos : 0 < out.coldExterior.denominator.val
  hot_pos : 0 < out.hotExterior.denominator.val
  covariance_pos : 0 < out.covariance.denominator.val
  cold : out.coldExterior.decode = frame.coldExterior g
  hot : out.hotExterior.decode = frame.hotExterior g
  covariance : out.covariance.decode = frame.covariance g v

/-- All three published upper-triangle entries decode to the original rational forms. -/
theorem replay_readouts_spec (frame : FrameWords) (g : GramWords) (v : VarianceWords)
    (framePos : 0 < frame.denominator.val) (gramPos : 0 < g.denominator.val)
    (variancePos : 0 < v.denominator.val) :
    ∃ out, replayReadouts frame g v = ok out ∧ ReadoutsExact frame g v out := by
  have entry (i j : Mode) := read_entry_spec (frame.emissionRow i) (frame.emissionRow j)
    g.first g.cross g.second g.denominator v.cold v.hot
  obtain ⟨c00, h00, n00, run00, cold00, hot00, cov00⟩ := entry 0 0
  obtain ⟨c01, h01, n01, run01, cold01, hot01, cov01⟩ := entry 0 1
  obtain ⟨c11, h11, n11, run11, cold11, hot11, cov11⟩ := entry 1 1
  obtain ⟨gram, covariance, scales, gramVal, covVal, _, _⟩ :=
    read_scales_spec frame.denominator g.denominator v.denominator
  have gramEq : gram.val = gramScale frame g := gramVal
  have covEq : covariance.val = covarianceScale frame g v := covVal
  have gramPositive : 0 < gram.val := by
    rw [gramEq, gramScale]
    exact Nat.mul_pos (Nat.mul_pos framePos framePos) gramPos
  have covPositive : 0 < covariance.val := by
    rw [covEq, covarianceScale, ← gramEq]
    exact Nat.mul_pos gramPositive variancePos
  let out : ReadoutWords := ⟨⟨![c00, c01, c11], gram⟩,
    ⟨![h00, h01, h11], gram⟩, ⟨![n00, n01, n11], covariance⟩⟩
  refine ⟨out, by simp [replayReadouts, run00, run01, run11, scales, out],
    ⟨gramEq, gramEq, covEq, gramPositive, gramPositive, covPositive, ?_, ?_, ?_⟩⟩
  · apply decode_slots (cold_transpose frame g)
    intro s
    fin_cases s <;>
      simp [out, ExteriorWords.value, exteriorSlots, gramEq, cold00, cold01, cold11,
        cold_entry frame g framePos gramPos]
  · apply decode_slots (hot_transpose frame g)
    intro s
    fin_cases s <;>
      simp [out, ExteriorWords.value, exteriorSlots, gramEq, hot00, hot01, hot11,
        hot_entry frame g framePos gramPos]
  · apply decode_slots (covariance_transpose frame g v)
    intro s
    fin_cases s <;>
      simp [out, ExteriorWords.value, exteriorSlots, covEq, cov00, cov01, cov11,
        covariance_entry frame g v framePos gramPos variancePos]

/-- The completion statements refer to the covariance decoded from the dispatched words. -/
structure ReceiptSound (frame : FrameWords) (g : GramWords) (v : VarianceWords) (answer : Bool)
    (out : ReadoutWords) : Prop where
  readouts : ReadoutsExact frame g v out
  real : CovariancePossible ((Rat.castHom ℝ).mapMatrix frame.reference)
    (v.coldValue : ℝ) (v.hotValue : ℝ) ((Rat.castHom ℝ).mapMatrix out.covariance.decode)
  rational : answer = true ↔
    CovariancePossible frame.reference v.coldValue v.hotValue out.covariance.decode
  gaussian : ∃ U : Full ℂ,
    U.conjTranspose * U = 1 ∧
    (∀ i j, U i (Sum.inl j) = ((Rat.castHom ℂ).mapMatrix frame.reference) i (Sum.inl j)) ∧
    (∀ i j, GaussianRational (U i j)) ∧
    TwoBathCovariance.complexEmission U (v.coldValue : ℝ) (v.hotValue : ℝ) =
      (Rat.castHom ℂ).mapMatrix out.covariance.decode

theorem replay_sound {frame : FrameWords} {g : GramWords} {v : VarianceWords} {root : U32}
    {answer : Bool} (checks : AllChecks frame g v root answer) :
    ∃ out, replayReadouts frame g v = ok out ∧ ReceiptSound frame g v answer out := by
  obtain ⟨out, run, values⟩ :=
    replay_readouts_spec frame g v checks.frame_pos checks.gram_pos checks.variance_pos
  refine ⟨out, run, ⟨values, ?_, ?_, ?_⟩⟩
  · rw [values.covariance]
    exact checks.real_completion
  · rw [values.covariance]
    exact checks.rational_completion_iff
  · rw [values.covariance]
    exact checks.gaussian_completion

end Max.TwoBathCovarianceReplay
