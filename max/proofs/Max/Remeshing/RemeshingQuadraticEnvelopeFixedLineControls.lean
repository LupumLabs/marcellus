import Max.Remeshing.RemeshingQuadraticEnvelopeGuardFaceControls

/-! # A cap-preserving perturbation that breaks descent near a fixed line

The anchor is the payoff for the identity metric and the third state coordinate.
The base maximum has a quadratic transverse descent margin in both modes.
Subtracting a small rational square from its other piece preserves the anchor
and cap. The perturbed piece wins arbitrarily near the first mode's fixed line,
where its first-order transverse derivative term can cause strict increase.
-/

namespace Max.RemeshingQuadraticEnvelope.FixedLineControls

set_option autoImplicit false

open Matrix
open GuardFaceControls (Coord Aug four generator load anchor eta)
open scoped Matrix

private theorem four_eta (y : Aug → ℝ) :
    four (y (.inl 0)) (y (.inl 1)) (y (.inl 2)) (y (.inr ())) = y := by
  funext u
  rcases u with i | ⟨⟩
  · fin_cases i <;> rfl
  · rfl

def base : Form Aug := diagonal (four 1 1 (1/4) 0)

private def perturbationNormal : Aug → ℚ := four 1 1 0 0

/-- Lower the second piece by `ε` times the square of the sum of the first two coordinates. -/
def perturbed (ε : ℚ) : Form Aug :=
  base - ε • vecMulVec perturbationNormal perturbationNormal

def pieces (ε : ℚ) : Fin 2 → Form Aug := ![anchor, perturbed ε]

@[simp] private theorem pieces_perturbed (ε : ℚ) : pieces ε 1 = perturbed ε := rfl

@[simp] private theorem perturbed_zero : perturbed 0 = base := by simp [perturbed]

noncomputable section

def envelope (ε : ℚ) (y : Aug → ℝ) : ℝ := maxValue (fun i => eval (pieces ε i)) y

private theorem envelope_eq_max (ε : ℚ) (y : Aug → ℝ) :
    envelope ε y = max (eval anchor y) (eval (perturbed ε) y) := by
  apply le_antisymm
  · refine (maxValue_le_iff _ _ _).2 (fun i => ?_)
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (piece_le_maxValue (fun i => eval (pieces ε i)) y 0)
      (piece_le_maxValue (fun i => eval (pieces ε i)) y 1)

private def planarNormal (m : Fin 2) (a b : ℝ) : ℝ := ![b, (4 * a - 3 * b) / 5] m

private def readRate (m : Fin 2) : ℝ := eta m

private theorem readRate_ge_one (m : Fin 2) : 1 ≤ readRate m := by
  fin_cases m <;> norm_num [readRate, eta]

/-- Squared Euclidean distance to the mode's fixed line, with the multiplier omitted. -/
def transverseSq (m : Fin 2) (y : Aug → ℝ) : ℝ :=
  planarNormal m (y (.inl 0)) (y (.inl 1)) ^ 2 + y (.inl 2) ^ 2

private theorem transverseSq_nonneg (m : Fin 2) (y : Aug → ℝ) : 0 ≤ transverseSq m y := by
  unfold transverseSq
  positivity

private theorem eval_four (h : Form Aug) (a b z lam : ℝ) :
    eval h (four a b z lam) =
      a * ((h (.inl 0) (.inl 0) : ℝ) * a + (h (.inl 0) (.inl 1) : ℝ) * b +
        (h (.inl 0) (.inl 2) : ℝ) * z + (h (.inl 0) (.inr ()) : ℝ) * lam) +
      b * ((h (.inl 1) (.inl 0) : ℝ) * a + (h (.inl 1) (.inl 1) : ℝ) * b +
        (h (.inl 1) (.inl 2) : ℝ) * z + (h (.inl 1) (.inr ()) : ℝ) * lam) +
      z * ((h (.inl 2) (.inl 0) : ℝ) * a + (h (.inl 2) (.inl 1) : ℝ) * b +
        (h (.inl 2) (.inl 2) : ℝ) * z + (h (.inl 2) (.inr ()) : ℝ) * lam) +
      lam * ((h (.inr ()) (.inl 0) : ℝ) * a + (h (.inr ()) (.inl 1) : ℝ) * b +
        (h (.inr ()) (.inl 2) : ℝ) * z + (h (.inr ()) (.inr ()) : ℝ) * lam) := by
  simp [eval, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, four,
    Matrix.cons_val_two]

private theorem anchor_eval (a b z lam : ℝ) :
    eval anchor (four a b z lam) = a ^ 2 + b ^ 2 + z ^ 2 + 2 * lam * z := by
  rw [eval_four]
  norm_num [anchor, payoffForm, load, Matrix.one_apply, Matrix.cons_val_two, Fin.ext_iff,
    Fin.val_ofNat]
  ring

private theorem base_eval (a b z lam : ℝ) :
    eval base (four a b z lam) = a ^ 2 + b ^ 2 + z ^ 2 / 4 := by
  rw [eval_four]
  norm_num [base, four, diagonal, Matrix.cons_val_two, Fin.ext_iff, Fin.val_ofNat,
    Sum.inl_ne_inr, Sum.inr_ne_inl]
  ring

private theorem perturbed_eval (ε : ℚ) (a b z lam : ℝ) :
    eval (perturbed ε) (four a b z lam) =
      a ^ 2 + b ^ 2 + z ^ 2 / 4 - (ε : ℝ) * (a + b) ^ 2 := by
  rw [eval_four]
  norm_num [perturbed, base, perturbationNormal, four, diagonal, vecMulVec, smul_eq_mul,
    Matrix.cons_val_two, Fin.ext_iff, Fin.val_ofNat, Sum.inl_ne_inr, Sum.inr_ne_inl]
  ring

/-- Each coefficient moves by at most the perturbation parameter. -/
theorem coefficient_change_le (ε : ℚ) (hε : 0 ≤ ε) (i j : Aug) :
    |perturbed ε i j - base i j| ≤ ε := by
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals
    simp [perturbed, perturbationNormal, four, vecMulVec, smul_eq_mul,
      Matrix.cons_val_two, hε, abs_of_nonneg hε]

private theorem perturbed_le_base (ε : ℚ) (hε : 0 ≤ ε) (y : Aug → ℝ) :
    eval (perturbed ε) y ≤ eval base y := by
  have hεr : 0 ≤ (ε : ℝ) := by exact_mod_cast hε
  rw [← four_eta y, perturbed_eval, base_eval]
  exact sub_le_self _ (mul_nonneg hεr (sq_nonneg _))

/-- The perturbation preserves the anchor and lowers the maximum within the same global cap. -/
theorem cap_preserved (ε : ℚ) (hε : 0 ≤ ε) (y : Aug → ℝ) :
    eval anchor y ≤ envelope ε y ∧ envelope ε y ≤ envelope 0 y ∧
      envelope 0 y ≤ eval anchor y + (4/3) * y (.inr ()) ^ 2 := by
  rw [envelope_eq_max ε, envelope_eq_max 0, perturbed_zero]
  refine ⟨le_max_left _ _, max_le_max le_rfl (perturbed_le_base ε hε y), max_le ?_ ?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  · rw [← four_eta y, base_eval, anchor_eval]
    change _ ≤ _ + (4/3) * y (.inr ()) ^ 2
    nlinarith only [sq_nonneg (y (.inl 2) + (4/3) * y (.inr ()))]

theorem base_cap_attained :
    envelope 0 (four 0 0 (-4/3) 1) = eval anchor (four 0 0 (-4/3) 1) + 4/3 := by
  norm_num [envelope_eq_max, anchor_eval, base_eval, max_def]

private theorem anchor_derivative_form (m : Fin 2) :
    generatorDerivative (generator m) anchor =
      ![four (four 0 0 0 0) (four 0 (-2) 0 0) (four 0 0 (-2) (-1)) (four 0 0 (-1) 0),
        four (four (-32/25) (24/25) 0 0) (four (24/25) (-18/25) 0 0)
          (four 0 0 (-4) (-2)) (four 0 0 (-2) 0)] m := by
  fin_cases m <;> decide +kernel

private theorem base_derivative_form (m : Fin 2) :
    generatorDerivative (generator m) base =
      ![diagonal (four 0 (-2) (-1/2) 0),
        four (four (-32/25) (24/25) 0 0) (four (24/25) (-18/25) 0 0)
          (four 0 0 (-1) 0) (four 0 0 0 0)] m := by
  fin_cases m <;> decide +kernel

private theorem anchor_derivative_eval (m : Fin 2) (a b z lam : ℝ) :
    eval (generatorDerivative (generator m) anchor) (four a b z lam) =
      -2 * planarNormal m a b ^ 2 - 2 * readRate m * (z ^ 2 + z * lam) := by
  rw [anchor_derivative_form, eval_four]
  fin_cases m <;> norm_num [four, planarNormal, readRate, eta, Matrix.cons_val_two] <;> ring

private theorem base_derivative_eval (m : Fin 2) (a b z lam : ℝ) :
    eval (generatorDerivative (generator m) base) (four a b z lam) =
      -2 * planarNormal m a b ^ 2 - readRate m * z ^ 2 / 2 := by
  rw [base_derivative_form, eval_four]
  fin_cases m <;>
    norm_num [four, diagonal, planarNormal, readRate, eta, Matrix.cons_val_two, Fin.ext_iff,
      Fin.val_ofNat, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

/-- At every active piece of the base maximum, including ties, the derivative is
at most minus half the squared distance to the mode's fixed line. -/
theorem base_active_derivative (m i : Fin 2) (y : Aug → ℝ)
    (hi : eval (pieces 0 i) y = envelope 0 y) :
    eval (generatorDerivative (generator m) (pieces 0 i)) y ≤ -(transverseSq m y) / 2 := by
  rw [← four_eta y] at hi ⊢
  let a := y (.inl 0)
  let b := y (.inl 1)
  let z := y (.inl 2)
  let lam := y (.inr ())
  change _ ≤ -(planarNormal m a b ^ 2 + z ^ 2) / 2
  have hr := readRate_ge_one m
  have hr₀ : 0 ≤ readRate m := zero_le_one.trans hr
  have hrate : z ^ 2 ≤ readRate m * z ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr (sq_nonneg z)
  fin_cases i
  · change eval anchor (four a b z lam) = envelope 0 (four a b z lam) at hi
    rw [envelope_eq_max, perturbed_zero] at hi
    have hguard := (le_max_right _ _).trans_eq hi.symm
    rw [base_eval, anchor_eval] at hguard
    have hread : z ^ 2 / 2 ≤ z ^ 2 + z * lam := by
      nlinarith only [hguard, sq_nonneg z]
    have hweighted := mul_le_mul_of_nonneg_left hread hr₀
    change eval (generatorDerivative (generator m) anchor) (four a b z lam) ≤ _
    rw [anchor_derivative_eval]
    nlinarith only [hweighted, hrate, sq_nonneg (planarNormal m a b)]
  · change eval (generatorDerivative (generator m) (perturbed 0)) (four a b z lam) ≤ _
    rw [perturbed_zero, base_derivative_eval]
    nlinarith only [hrate, sq_nonneg (planarNormal m a b)]

private theorem first_lift : liftGenerator (generator 0) = diagonal (four 0 (-1) (-1) 0) := by
  decide +kernel

private theorem perturbed_derivative_form (ε : ℚ) :
    generatorDerivative (generator 0) (perturbed ε) =
      four (four 0 ε 0 0) (four ε (-2 + 2 * ε) 0 0) (four 0 0 (-1/2) 0) (four 0 0 0 0) := by
  rw [generatorDerivative, first_lift, diagonal_transpose]
  ext i j
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal]
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals
    norm_num [perturbed, perturbationNormal, base, four, vecMulVec, diagonal, smul_eq_mul,
      Matrix.cons_val_two, Fin.ext_iff, Fin.val_ofNat, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

private theorem perturbed_derivative_eval (ε : ℚ) (a b z lam : ℝ) :
    eval (generatorDerivative (generator 0) (perturbed ε)) (four a b z lam) =
      -2 * b ^ 2 - z ^ 2 / 2 + 2 * (ε : ℝ) * b * (a + b) := by
  rw [perturbed_derivative_form, eval_four]
  norm_num [four, Matrix.cons_val_two]
  ring

/-- The derivative error has a term linear in transverse displacement at the fixed line. -/
theorem first_mode_derivative_error (ε : ℚ) (y : Aug → ℝ) :
    eval (generatorDerivative (generator 0) (perturbed ε)) y -
        eval (generatorDerivative (generator 0) base) y =
      2 * (ε : ℝ) * y (.inl 1) * (y (.inl 0) + y (.inl 1)) := by
  rw [← four_eta y, perturbed_derivative_eval, base_derivative_eval]
  norm_num [four, planarNormal, readRate, eta]

/-- The multiplier stays one while the transverse coordinates tend to zero. -/
def witness (ε : ℚ) : Aug → ℝ := four 1 ((ε : ℝ) / 2) (-(ε : ℝ)) 1

theorem witness_transverseSq (ε : ℚ) : transverseSq 0 (witness ε) = (5/4) * (ε : ℝ) ^ 2 := by
  norm_num [transverseSq, witness, four, planarNormal, Matrix.cons_val_two]
  ring

private theorem cast_le_quarter (ε : ℚ) : ((ε : ℝ) ≤ 1/4) ↔ ε ≤ 1/4 := by
  have h : ((1/4 : ℚ) : ℝ) = 1/4 := by norm_num
  rw [← h, Rat.cast_le]

theorem witness_strict_winner (ε : ℚ) (hε : 0 < ε) (hsmall : ε ≤ 1/4) :
    eval anchor (witness ε) < eval (perturbed ε) (witness ε) := by
  have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hsmallr := (cast_le_quarter ε).2 hsmall
  have hsquare : (ε : ℝ) ^ 2 ≤ 1/16 := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left hsmallr hεr.le).trans (by linarith only [hsmallr])
  have hgap : 0 < (ε : ℝ) * (1 - 7 * (ε : ℝ) / 4 - (ε : ℝ) ^ 2 / 4) :=
    mul_pos hεr (by linarith only [hsmallr, hsquare])
  rw [witness, anchor_eval, perturbed_eval]
  nlinarith only [hgap]

theorem witness_piece_derivative (ε : ℚ) :
    eval (generatorDerivative (generator 0) (perturbed ε)) (witness ε) = (ε : ℝ) ^ 3 / 2 := by
  rw [witness, perturbed_derivative_eval]
  ring

/-- The actual matrix exponential, with the multiplier held fixed. -/
def transition (m : Fin 2) (t : ℝ) (y : Aug → ℝ) : Aug → ℝ :=
  augment (Flow.transition ((generator m).map (Rat.castHom ℝ)) t (fun i => y (.inl i))) (y (.inr ()))

@[simp] theorem transition_zero (m : Fin 2) (y : Aug → ℝ) : transition m 0 y = y := by
  funext u
  cases u <;> simp [transition, augment]

private theorem piece_hasDerivAt (ε : ℚ) (m i : Fin 2) (y : Aug → ℝ) (t : ℝ) :
    HasDerivAt (fun s => eval (pieces ε i) (transition m s y))
      (eval (generatorDerivative (generator m) (pieces ε i)) (transition m t y)) t :=
  eval_hasDerivAt_generator_transition (generator m) (pieces ε i) (fun j => y (.inl j)) (y (.inr ())) t

/-- The base maximum descends along every nonnegative duration of either mode. -/
theorem base_flow_le (m : Fin 2) (y : Aug → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    envelope 0 (transition m t y) ≤ envelope 0 y := by
  refine maxValue_flow_le_of_active_deriv_nonpos (fun i => eval (pieces 0 i))
    (fun i => eval (generatorDerivative (generator m) (pieces 0 i)))
    (transition m) (transition_zero m) (piece_hasDerivAt 0 m) (fun i x hi => ?_) y t ht
  exact (base_active_derivative m i x hi).trans (by
    linarith only [transverseSq_nonneg m x])

private theorem envelope_hasDerivAt_of_second_wins (ε : ℚ) (y : Aug → ℝ)
    (hwin : eval anchor y < eval (perturbed ε) y) :
    HasDerivAt (fun t => envelope ε (transition 0 t y))
      (eval (generatorDerivative (generator 0) (perturbed ε)) y) 0 := by
  change HasDerivAt (maxValue (fun i t => eval (pieces ε i) (transition 0 t y))) _ _
  apply Flow.maxValue_hasDerivAt_of_unique_active (i := 1)
  · simpa only [transition_zero, pieces_perturbed] using piece_hasDerivAt ε 0 1 y 0
  · intro j
    exact (piece_hasDerivAt ε 0 j y 0).continuousAt
  · intro j hj
    fin_cases j
    · rw [transition_zero]
      exact hwin
    · exact (hj rfl).elim

/-- The perturbed envelope itself has positive derivative along the first flow. -/
theorem witness_envelope_derivative (ε : ℚ) (hε : 0 < ε) (hsmall : ε ≤ 1/4) :
    HasDerivAt (fun t => envelope ε (transition 0 t (witness ε))) ((ε : ℝ) ^ 3 / 2) 0 := by
  simpa only [witness_piece_derivative] using
    envelope_hasDerivAt_of_second_wins ε (witness ε) (witness_strict_winner ε hε hsmall)

theorem witness_base_envelope_derivative (ε : ℚ) (hε : 0 < ε) (hsmall : ε ≤ 1/4) :
    HasDerivAt (fun t => envelope 0 (transition 0 t (witness ε))) (-(ε : ℝ) ^ 2) 0 := by
  have hwin : eval anchor (witness ε) < eval (perturbed 0) (witness ε) := by
    rw [perturbed_zero]
    exact (witness_strict_winner ε hε hsmall).trans_le (perturbed_le_base ε hε.le _)
  have h := envelope_hasDerivAt_of_second_wins 0 (witness ε) hwin
  rw [perturbed_zero] at h
  convert h using 1
  rw [witness, base_derivative_eval]
  norm_num [planarNormal, readRate, eta]
  ring

/-- The derivative error between the two maxima stays bounded below relative
to the squared transverse distance as the rational coefficients vary. -/
theorem witness_derivative_error_lower_bound (ε : ℚ) (hε : 0 < ε) (hsmall : ε ≤ 1/4) :
    (4/5) * transverseSq 0 (witness ε) <
      deriv (fun t => envelope ε (transition 0 t (witness ε))) 0 -
        deriv (fun t => envelope 0 (transition 0 t (witness ε))) 0 := by
  have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
  rw [(witness_envelope_derivative ε hε hsmall).deriv,
    (witness_base_envelope_derivative ε hε hsmall).deriv, witness_transverseSq]
  nlinarith only [pow_pos hεr 3]

theorem sufficiently_short_steps_increase (ε : ℚ) (hε : 0 < ε) (hsmall : ε ≤ 1/4) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, envelope ε (witness ε) < envelope ε (transition 0 t (witness ε)) := by
  have hεr : 0 < (ε : ℝ) := by exact_mod_cast hε
  simpa only [transition_zero] using Flow.exists_right_strict_increase
    (witness_envelope_derivative ε hε hsmall) (show 0 < (ε : ℝ) ^ 3 / 2 by positivity)

/-- The coefficient change, squared transverse distance, and violating duration
can all be made arbitrarily small. -/
theorem arbitrarily_small_perturbations_break_descent (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1/4 ∧
      (∀ i j, ((|perturbed ε i j - base i j| : ℚ) : ℝ) < δ) ∧
      transverseSq 0 (witness ε) < δ ∧
      ∃ t ∈ Set.Ioo 0 δ, envelope ε (witness ε) < envelope ε (transition 0 t (witness ε)) := by
  obtain ⟨ε, hpos, hsmall⟩ := exists_rat_btwn (lt_min hδ (by norm_num : (0 : ℝ) < 1/4))
  have hε : 0 < ε := by exact_mod_cast hpos
  have hquarter := hsmall.trans_le (min_le_right _ _)
  have hquarterQ := (cast_le_quarter ε).1 hquarter.le
  have hεlt := hsmall.trans_le (min_le_left _ _)
  refine ⟨ε, hε, hquarterQ, ?_, ?_, ?_⟩
  · intro i j
    have h : ((|perturbed ε i j - base i j| : ℚ) : ℝ) ≤ (ε : ℝ) := by
      exact_mod_cast coefficient_change_le ε hε.le i j
    exact h.trans_lt hεlt
  · rw [witness_transverseSq]
    have hpos' : 0 ≤ 1 - (5/4) * (ε : ℝ) := by linarith only [hquarter]
    exact (show (5/4) * (ε : ℝ) ^ 2 ≤ (ε : ℝ) by
      nlinarith only [mul_nonneg hpos.le hpos']).trans_lt hεlt
  · obtain ⟨u, hu, hstep⟩ := sufficiently_short_steps_increase ε hε hquarterQ
    obtain ⟨t, ht, htu⟩ := exists_between (lt_min hδ hu)
    exact ⟨t, ⟨ht, htu.trans_le (min_le_left _ _)⟩, hstep t ⟨ht, htu.trans_le (min_le_right _ _)⟩⟩

end

end Max.RemeshingQuadraticEnvelope.FixedLineControls

/-- info: 'Max.RemeshingQuadraticEnvelope.FixedLineControls.cap_preserved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.FixedLineControls.cap_preserved

/-- info: 'Max.RemeshingQuadraticEnvelope.FixedLineControls.base_flow_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.FixedLineControls.base_flow_le

/-- info: 'Max.RemeshingQuadraticEnvelope.FixedLineControls.first_mode_derivative_error'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.FixedLineControls.first_mode_derivative_error

/-- info: 'Max.RemeshingQuadraticEnvelope.FixedLineControls.witness_derivative_error_lower_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.FixedLineControls.witness_derivative_error_lower_bound

/-- info: 'Max.RemeshingQuadraticEnvelope.FixedLineControls.arbitrarily_small_perturbations_break_descent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingQuadraticEnvelope.FixedLineControls.arbitrarily_small_perturbations_break_descent
